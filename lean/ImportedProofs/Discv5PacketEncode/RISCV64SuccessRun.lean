import ImportedProofs.Discv5PacketEncode.RISCV64StartEncoding
import ImportedProofs.Discv5PacketEncode.RISCV64ExitRun
import ImportedProofs.Discv5PacketEncode.RISCV64PublishWire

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
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Reseed.RISCV64 (PeerWrite)
open Discv5.Bucket.RISCV64 (savedGpr)

structure SuccessTrace where
  clear : List BlockTrace
  plain : BlockTrace
  wire : PublicationTrace
  exit : LocalTrace

def SuccessRun (linked : LinkedImage) (p : Placement) (base : Address)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (a : Authdata)
    (text : Address → Prop) (peer : Nat → Option (PeerWrite (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary)) (tick : Nat)
    (s : Machine) (tr : SuccessTrace) (out : Machine) : Prop :=
  let t := checkedState linked p base l s i
  BodyReplay linked base (link s) s (checkTrace linked p base l s i) t ∧
  ∃ mid u target,
    HeaderRun (HeaderBlock linked p base (link s) l f i a text) (headerOrder i.flag) t tr.clear mid ∧
    SupplyBlock linked p base (link s) l f i a .plain mid tr.plain u ∧
    PublicationRun linked p base (link s) l f i a text peer tick u tr.wire target ∧
    SuccessExit linked base f s target tr.exit out

theorem success_run (copy : Equal Copy.RISCV64.requirements)
    (store : Equal StoreBE.RISCV64.requirements)
    (w : Workspace l f i text)
    (arch : f.isa = .riscv64) (ptr : f.sp = stackPointer s)
    (entry : SaveEntry linked p s base (link s))
    (region : ∀ t, Frame p s t → RouteReady linked p t base (link s))
    (data : GuardInputs p s l.head l.dest l.key l.message.base l.packet.base i.flag.toBitVec l.recordCount
      (BitVec.ofNat 64 i.message.size) (BitVec.ofNat 64 l.packet.bytes))
    {h n : Nat} (choice : l.statusChoice i = .write h n)
    (input : Arguments (ramView p s) l i)
    (host : BodyHost linked p base (link s) l f i text (checkedState linked p base l s i))
    (cipher : CipherHost linked p base l f text (checkedState linked p base l s i))
    (restore : ∀ t, CipherState p text (checkedState linked p base l s i) t →
      ∀ u, Routing t u → RestorePlatform linked p s u base)
    (peer : Nat → Option (PeerWrite (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary)) (tick : Nat) :
    ∃ a tr out, prepare i = .ok a ∧ h = (clear i a).size ∧ n = (resultBytes i a).size ∧
      l.expected i = .ok ⟨clear i a,resultBytes i a⟩ ∧
      SuccessRun linked p base l f i a text peer tick s tr out ∧
      StackChanges l f text (ramView p s) (ramView p (checkedState linked p base l s i)) ∧
      out.regs.get? .PC = some (link s) ∧ out.regs.get? .x2 = s.regs.get? .x2 ∧
      out.regs.get? .x10 = some 0#64 ∧
      (∀ k < 13, savedGpr out k = savedGpr s k) ∧
      fixedRegs out = fixedRegs s ∧ Ambient p s out ∧
      Outputs (ramView p out) l i a ∧
      ReturnFrame l f text (ramView p (checkedState linked p base l s i)) (ramView p out) := by
  obtain ⟨guard,route,stable,_,a,ok,s₁,s₂,reference,_,blocks,mid,plain,u,header,
      first,ambient,frame,initial,ready⟩ :=
    start_encoding copy store w arch ptr entry region data choice input host
  have current := cipher.initial.advance ambient frame.toReturnFrame
  obtain ⟨wire,target,published,last,returned,kept,outputs,platformWire,wireEffects⟩ :=
    publish_wire copy w arch (buffer_sizes w.valid ok) cipher current peer tick initial ready
  have protectedFrame := frame.toReturnFrame.join kept
  have distinct : DistinctSlots p s := by
    have inside (q) (hit : (stack s).Contains q) : f.stack.Contains q := by
      apply w.stack.local_range (size := 2464) (by rw [Frame.depth,arch]; decide)
      rw [ptr]
      exact hit
    intro x y hx hy eq
    exact host.words.host.current.site.unique x (.inr (.inl (inside x hx))) y
      (.inl (inside y hy)) (congrArg BitVec.toNat eq)
  obtain ⟨ops,out,ending,pc,sp,_,zero,regs,finishKept,finalStep,final,preserved⟩ :=
    return_success arch ptr entry distinct route last (restore target returned)
      protectedFrame outputs
  have initialFrame := (entry_path entry data).2.2.1
  have regsKept := initialFrame.stable.1
  have check := route.ambient p
  have beginState : Ambient p s (checkedState linked p base l s i) :=
    ⟨initialFrame.system.trans check.system,congrArg Prod.fst (checked_fixed entry data route),
      congrArg Prod.snd (checked_fixed entry data route),fun _ => cipher.live,
      initialFrame.stable.2.trans check.ram,check.tags.trans regsKept.tags,
      check.output.trans regsKept.effects,check.cycles.trans regsKept.cycles,
      check.choice.trans regsKept.nondeterminism⟩
  have beforeExit : Ambient p (checkedState linked p base l s i) target :=
    ⟨returned.system,(congrArg Prod.fst platformWire).trans ambient.gp,
      (congrArg Prod.snd platformWire).trans ambient.tp,fun _ => returned.live,
      returned.ram,wireEffects.tags.trans ambient.tags,wireEffects.output.trans ambient.output,
      wireEffects.counter.trans ambient.cycles,wireEffects.choice.trans ambient.choice⟩
  exact ⟨a,⟨blocks,plain,wire,ops⟩,out,ok,s₁,s₂,reference,
    ⟨guard,mid,u,target,header,first,published,ending⟩,
    stable,pc,sp,zero,regs,
    finishKept.trans (platformWire.trans (ambient.fixed.trans (checked_fixed entry data route))),
    (beginState.trans beforeExit).trans finalStep,final,preserved⟩

end Discv5.PacketEncode.RISCV64
