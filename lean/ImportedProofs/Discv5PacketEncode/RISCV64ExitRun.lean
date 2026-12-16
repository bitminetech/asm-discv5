import ImportedProofs.Discv5PacketEncode.RISCV64Platform
import ImportedProofs.Discv5PacketEncode.RISCV64ExitWords

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view advanceData)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.Copy.RISCV64 (pointer count sourcePointer)

set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

variable {linked : LinkedImage} {base stop : Address} {p : Placement} {s : Machine}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (stackPointer savedGpr)

noncomputable def successOps (linked : LinkedImage) (base : Address) (s t : Machine) : LocalTrace :=
  let u := advanceData t (base+494#64) .x10 0#64
  [(t,siteAt linked 156),(u,siteAt linked 157)] ++
    exitTrace linked s (branchState u (sitePC linked base 159)) base

structure SuccessExit (linked : LinkedImage) (base : Address) (f : Discv5.PacketEncode.Frame)
    (s t : Machine) (ops : LocalTrace) (out : Machine) : Prop where
  pc : t.regs.get? .PC = some (sitePC linked base 156)
  stack : t.regs.get? .x2 = some f.workingSP
  path : BodyReplay linked base (link s) t ops out
  trace : ops = successOps linked base s t

theorem SuccessExit.steps {ops} {t out : Machine}
    (run : SuccessExit linked base f s t ops out) : ops.length = 19 := by
  rw [run.trace]
  rfl

theorem return_success {t : Machine}
    (arch : f.isa = .riscv64) (ptr : f.sp = stackPointer s)
    (entry : SaveEntry linked p s base (link s))
    (distinct : DistinctSlots p s)
    (route : Routing (initialArgs p base l s i) (checkedState linked p base l s i))
    (last : AtBody linked p base (link s) l f i a text 156 t)
    (restore : ∀ u, Routing t u → RestorePlatform linked p s u base)
    (frame : ReturnFrame l f text (ramView p (checkedState linked p base l s i)) (ramView p t))
    (ready : Outputs (ramView p t) l i a) :
    ∃ ops out, SuccessExit linked base f s t ops out ∧
      out.regs.get? .PC = some (link s) ∧ out.regs.get? .x2 = s.regs.get? .x2 ∧
      out.mem = t.mem ∧ out.regs.get? .x10 = some 0#64 ∧
      (∀ k < 13, savedGpr out k = savedGpr s k) ∧
      fixedRegs out = fixedRegs t ∧ Outputs (ramView p out) l i a ∧
      ReturnFrame l f text (ramView p (checkedState linked p base l s i)) (ramView p out) := by
  have words := exit_words entry distinct arch ptr route frame
  let u := branchState (advanceData t (base+494#64) .x10 0#64) (sitePC linked base 159)
  obtain ⟨beginning,pc,zero,r⟩ := success_path last.host.words.host.current.route last.pc
  have env := restore u r
  have post : RestoreEntry linked p s u base :=
    ⟨env.ready,env.user,env.readAddress,env.dataProfile,env.stackReadRam,words,
      env.linkReg,env.linkAligned⟩
  have sp : u.regs.get? .x2 = some (stack s).base := by
    have kept : u.regs.get? .x2 = t.regs.get? .x2 := by
      simp [u,branchState,advanceData,read_put_other]
    rw [kept,last.stack,Frame.workingSP,Frame.privateSize,arch,ptr]
    rfl
  obtain ⟨out,path,finished,mem,target,code,stackEnd,regs⟩ := finish entry post pc sp
  have same : out.mem = t.mem := mem
  have viewEq : ramView p out = ramView p t := by
    unfold ramView
    apply congrArg Arm64.Memory.ofFn
    funext q
    change (out.mem[(p.physical q).toNat]?).getD 0 = (t.mem[(p.physical q).toNat]?).getD 0
    rw [same]
  exact ⟨_,out,⟨last.pc,last.stack,beginning.append path,rfl⟩,target,stackEnd,same,code.trans zero,regs,
    finished.fixed.trans r.fixed,    by rw [viewEq]; exact ready,by rw [viewEq]; exact frame⟩

end Discv5.PacketEncode.RISCV64
