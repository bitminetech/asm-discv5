import ImportedProofs.Discv5OnMessagePacket.RISCV64ChallengeMap
import ImportedProofs.Discv5OnMessagePacket.ChallengeAreas

namespace Discv5.ChallengeFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding pointer rightPointer link)
open Discv5.Bucket.RISCV64 (Placement view OrdinaryWordWrite savedGpr)
open Discv5.PacketEncode.RISCV64 (ramView)
open OnMessagePacket (ChallengeView challengeSlot challengeTable challenge_areas
  challenge_slot challenge_table marker_inside marker stack_slice Pass)
open SendMessage (Layout)
open OnMessagePacket.RISCV64 (Arguments challenge_map challenge_args)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxHeartbeats 2400000
set_option maxRecDepth 36000

structure PacketHost (l : Layout) (placement : Placement) (s : Machine) (base : Address) : Prop where
  alignment : base.toNat % 4 = 0
  callerValid : (callerCode base).Valid
  calleeValid : (calleeCode base).Valid
  calleeBelow : 6240 ≤ base.toNat
  callerLoaded : Loaded placement s base
  calleeLoaded : Discv5.Model.ByteEqual.RISCV64.ImageMapped (view placement s) (target base)
  codeApart : (calleeCode base).Disjoint (callerCode base)
  linkAligned : (link s).toNat % 2 = 0
  linkExecutable : placement.executable (link s)
  saved : ∀ i < 13, ∃ value, savedGpr s i = some value
  platform : Boundary placement s base
  code : ∀ q, (callerCode base).Contains q ∨ (calleeCode base).Contains q →
    ¬l.stack.Contains q ∧ ¬l.stateArea.Contains q
  returnAway : ¬InputCode base (link s)
  resume : ∀ j < 4, ¬l.stack.Contains (link s + BitVec.ofNat 64 j)

theorem packet_entry {p : Placement} {base resume : Address} {s : Machine} {l : Layout} {d : SendMessage.Input}
    {pass : Pass} {i : OnMessagePacket.Input} {slot : Address}
    (valid : l.Valid d) (arch : l.isa = .riscv64)
    (args : Arguments l.scratch.base slot s pass.port)
    (data : ChallengeView l i (pass.slots i) (ramView p s))
    (pc : s.regs.get? .PC = some base)
    (regSP : s.regs.get? .x2 = some (l.sp - 112#64))
    (ra : s.regs.get? .x1 = some resume)
    (aligned : (stackPointer s).toNat % 16 = 0)
    (host : PacketHost l p s base) : Entry p s base := by
  obtain ⟨work,sender,udp,state,tab,addr,_⟩ := challenge_map args data
  obtain ⟨ctxFit,tabFit,nonzero,tableAlign,ctxArea,clockArea,idArea,epArea,ctxAlign,clockAlign⟩ :=
    challenge_areas valid
  have regs := challenge_args args
  have ptr : stackPointer s = l.sp - 112#64 := by rw [stackPointer,regSP]; rfl
  obtain ⟨lower,area⟩ := stack_slice valid (stackPointer s) 112 112 (by
    simp [Layout.depth,Layout.own,Layout.frame,Layout.linkBytes,PacketEncode.Frame.linkSize,
      PacketEncode.Frame.depth,arch]) ptr
  have sub : ∀ q, (stack s).Contains q → l.stack.Contains q := area.2
  have outside := fun q h => (host.code q h).1
  rw [← work] at ctxFit
  rw [← state] at tabFit
  rw [← tab] at nonzero
  have idValid : (needleLoan s).Valid := by rw [needleLoan,sender]; exact idArea.1
  have epValid : (endpointLoan s).Valid := by rw [endpointLoan,udp]; exact epArea.1
  have ctxIn : ∀ q, (contextLoan s).Contains q → l.scratch.Contains q := by
    rw [contextLoan,context,work]
    exact ctxArea.2
  have clockIn : ∀ q, (clockLoan s).Contains q → l.scratch.Contains q := by
    rw [clockLoan,clockAddress,work]
    exact clockArea.2
  have idIn : ∀ q, (needleLoan s).Contains q → l.scratch.Contains q := by
    rw [needleLoan,sender]
    exact idArea.2
  have epIn : ∀ q, (endpointLoan s).Contains q → l.scratch.Contains q := by
    rw [endpointLoan,udp]
    exact epArea.2
  have tableIn : ∀ q, (tableLoan p s).Contains q → l.stateArea.Contains q := by
    rw [tableLoan,tab]
    exact (challenge_table valid).1.2
  refine ⟨pc,
    host.alignment,
    host.callerValid,
    host.calleeValid,
    host.calleeBelow,
    host.callerLoaded,
    host.calleeLoaded,
    host.codeApart,
    by rw [ptr]; exact regSP,
    aligned,
    lower,
    ?_,
    by rw [work]; exact regs.1,
    by rw [sender]; exact regs.2.1,
    by rw [udp]; exact regs.2.2.1,
    by rw [any,regs.2.2.2]; rfl,
    by rw [clockAddress,work]; exact clockAlign,
    ctxFit,
    tabFit,
    idValid,
    epValid,
    nonzero,
    by rw [tab]; exact tableAlign,
    by rw [context,work]; exact ctxAlign,
    by rw [link,ra]; rfl,
    host.linkAligned,
    host.linkExecutable,
    ⟨host.returnAway,fun j hj h => host.resume j hj (sub _ h)⟩,
    host.saved,
    host.platform⟩
  intro q st
  refine ⟨fun code => outside _ code (sub _ st),?_⟩
  rintro ((ctx|clock)|(table|id|ep))
  · exact valid.stackScratch q ⟨sub q st,ctxIn q ctx⟩
  · exact valid.stackScratch q ⟨sub q st,clockIn q clock⟩
  · exact valid.stackState q ⟨sub q st,tableIn q table⟩
  · exact valid.stackScratch q ⟨sub q st,idIn q id⟩
  · exact valid.stackScratch q ⟨sub q st,epIn q ep⟩

end Discv5.ChallengeFind.RISCV64
