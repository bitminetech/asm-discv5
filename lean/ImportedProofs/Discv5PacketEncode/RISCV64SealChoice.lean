import ImportedProofs.Discv5PacketEncode.RISCV64KeepTail
import Proofs.Discv5PacketEncodeRISCV64Fork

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

open Discv5.Bucket.RISCV64 (word_regs)

noncomputable def choiceOps (linked : LinkedImage) (p : Placement) (base : Address)
    (f : Discv5.PacketEncode.Frame) (i : Input) (s : Machine) : LocalTrace :=
  let next : SiteIndex := if i.flag.toBitVec = 1#64 then 156 else 139
  let t := branchState (advanceData s (base+428#64) .x17 1#64) (sitePC linked base next)
  if i.flag = 1 then [(s,siteAt linked 137),(advanceData s (base+428#64) .x17 1#64,siteAt linked 138)]
  else [(s,siteAt linked 137),(advanceData s (base+428#64) .x17 1#64,siteAt linked 138)] ++ cipherListTrace linked p t base f.workingSP

noncomputable def decisionOps (linked : LinkedImage) (p : Placement) (base : Address)
    (f : Discv5.PacketEncode.Frame) (i : Input) (l : Layout) (a : Authdata) (s : Machine) : LocalTrace :=
  tailSlotTrace linked s ++ choiceOps linked p base f i (tailSlotState linked s base (Segment.sealedBody.dst l f i a))

structure DecisionRun (linked : LinkedImage) (p : Placement) (base stop : Address)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (a : Authdata)
    (s : Machine) (ops : LocalTrace) (t : Machine) : Prop where
  pc : s.regs.get? .PC = some (sitePC linked base 136)
  regs : BodyRegisters s l i a
  stack : s.regs.get? .x2 = some f.workingSP
  path : BodyReplay linked base stop s ops t
  trace : ops = decisionOps linked p base f i l a s

theorem DecisionRun.steps {ops} {t : Machine}
    (run : DecisionRun linked p base stop l f i a s ops t) :
    ops.length = if i.flag = 1 then 3 else 9 := by
  rw [run.trace]
  by_cases who : i.flag = 1
  · simp only [decisionOps,choiceOps,if_pos who]; rfl
  · simp only [decisionOps,choiceOps,if_neg who]; rfl

theorem choose_seal (w : Workspace l f i text)
    (sizes : Buffers l i a) (arch : f.isa = .riscv64)
    (start : AtBody linked p base stop l f i a text 137 s)
    (tail : TailPointer s l f i a) (packet : PacketPrefix (ramView p s) l i a) :
    ∃ ops t, BodyReplay linked base stop s ops t ∧ ops = choiceOps linked p base f i s ∧
      Ambient p s t ∧
      BodyFrame l f text (ramView p s) (ramView p t) ∧
      ((i.flag = 1 ∧ AtBody linked p base stop l f i a text 156 t ∧ Outputs (ramView p t) l i a) ∨
       (i.flag ≠ 1 ∧ AtBody linked p base stop l f i a text 145 t ∧ TailPointer t l f i a ∧
        SealReady (ramView p t) l f i a)) := by
  let next : SiteIndex := if i.flag.toBitVec = 1#64 then 156 else 139
  let t := branchState (advanceData s (base+428#64) .x17 1#64) (sitePC linked base next)
  obtain ⟨branch,pc,_⟩ := sealChoice_path start.host.words.host.current.route start.pc start.regs.flag
  have keep : Ambient p s t := ((Ambient.refl p s).data _ .x17 _ (by decide)).branch _
  have frame : BodyFrame l f text (ramView p s) (ramView p t) := .refl w _
  have regs : Preserved s t := by
    constructor <;> simp [t,branchState,advanceData,read_put_other]
  have sp : t.regs.get? .x2 = s.regs.get? .x2 := by
    simp [t,branchState,advanceData,read_put_other]
  have atNext : AtBody linked p base stop l f i a text next t := start.advance pc keep frame regs sp
  by_cases who : i.flag = 1
  · have hnext : next = 156 := by
      simp [next,who]
    rw [hnext] at atNext
    exact ⟨_,t,branch,(by simp only [choiceOps,if_pos who]),keep,frame,.inl ⟨who,atNext,packet.challenge sizes who⟩⟩
  · have other : i.flag.toBitVec ≠ 1#64 := fun h => who (UInt64.toBitVec_inj.mp h)
    have hnext : next = 139 := by
      simp only [next,if_neg other]
    rw [hnext] at atNext
    let u := cipherListState linked p t base f.workingSP
    obtain ⟨path,resume,ambient,preserved,stack,_⟩ :=
      cipher_block w atNext.pc atNext.host.words arch atNext.stack
    obtain ⟨same,ready⟩ :=
      prepare_seal linked p base t w sizes arch atNext.host.words.host.current.site.unique
        (atNext.host.words.buffer_mappings w arch).2.2 packet
    have ptr : TailPointer u l f i a := by
      simpa [TailPointer,u,cipherListState,cipherList5,cipherList4,cipherList3,cipherList2,
        cipherList1,storedWord,t,branchState,advanceData,read_put_other,word_regs] using tail
    exact ⟨_,u,branch.append path,(by simp only [choiceOps,if_neg who]; rfl),
      keep.trans ambient,frame.join same,
      .inr ⟨who,atNext.advance resume ambient same preserved stack,ptr,ready⟩⟩

end Discv5.PacketEncode.RISCV64
