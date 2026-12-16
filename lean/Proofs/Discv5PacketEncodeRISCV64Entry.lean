import Proofs.Discv5PacketEncodeRISCV64Retained
import Proofs.Discv5CandidateInsertRISCV64Start

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement view word_regs advanceData)
open Discv5.CandidateInsert.RISCV64 (mappedBytes_congr_at)

set_option maxRecDepth 37000
set_option maxHeartbeats 3300000

variable {linked : LinkedImage} {p : Placement} {base stop : Address} {s : Machine}

def OutsideStack (p : Placement) (s : Machine) (addr : Address) :=
  ∀ j < 8, ¬OwnsPhysical p s (p.physical (addr + BitVec.ofNat 64 j))

structure GuardInputs (p : Placement) (s : Machine) (head key dest msg out flag n message cap : Address) : Prop where
  arg0 : s.regs.get? .x10 = some head
  arg1 : s.regs.get? .x11 = some key
  arg2 : s.regs.get? .x12 = some dest
  arg3 : s.regs.get? .x13 = some msg
  arg4 : s.regs.get? .x14 = some out
  flagAway : OutsideStack p s (head+32#64)
  countAway : flag = 2#64 → OutsideStack p s (head+216#64)
  msgAway : flag ≠ 1#64 → OutsideStack p s (msg+16#64)
  capAway : OutsideStack p s out
  readFlag : ∀ t, Frame p s t → WordRead p t (head+32#64)
  readCount : flag = 2#64 → ∀ t, Frame p s t → ∀ u, Routing t u → WordRead p u (head+216#64)
  readMsg : flag ≠ 1#64 → ∀ t, Frame p s t → ∀ u, Routing t u → WordRead p u (msg+16#64)
  readCap : ∀ t, Frame p s t → ∀ u, Routing t u → WordRead p u out
  loadFlag : mappedBytes (view p s) (head+32#64) 8 = flag
  loadCount : flag = 2#64 → mappedBytes (view p s) (head+216#64) 8 = n
  loadMsg : flag ≠ 1#64 → mappedBytes (view p s) (msg+16#64) 8 = message
  loadCap : mappedBytes (view p s) out 8 = cap

theorem saved_read {t : Machine} (frame : Frame p s t) {addr : Address} (away : OutsideStack p s addr) :
    mappedBytes (view p t) addr 8 = mappedBytes (view p s) addr 8 := by
  apply mappedBytes_congr_at
  intro j hj
  exact congrArg (fun b : Option (BitVec 8) => b.getD 0) (frame.outside _ (away j hj))

theorem saved_arg (p : Placement) (s : Machine) (base : Address) (n : Nat) (r : Register)
    (arg : r = .x10 ∨ r = .x11 ∨ r = .x12 ∨ r = .x13 ∨ r = .x14) :
    (pushState p s base n).regs.get? r = s.regs.get? r := by
  have hpc : r ≠ .PC := by grind
  have hnext : r ≠ .nextPC := by grind
  have hsp : r ≠ .x2 := by grind
  have htemp : r ≠ .x5 := by grind
  induction n with
  | zero =>
    unfold pushState allocated combined highPart advanceData
    repeat rw [read_put_other _ _ _ _ (by grind)]
  | succ n ih =>
    unfold pushState
    rw [read_put_other _ _ _ _ (by grind),word_regs,read_put_other _ _ _ _ (by grind),ih]

def entryTrace (linked : LinkedImage) (p : Placement) (s : Machine)
    (base head key dest msg out flag : Address) :=
  (allocationTrace linked s base ++ spillTrace linked p s base 13) ++
    inputTrace linked (pushState p s base 13) base head key dest msg out flag

theorem entry_path (entry : SaveEntry linked p s base stop)
    {head key dest msg out flag n message cap : Address}
    (data : GuardInputs p s head key dest msg out flag n message cap) :
    let t := inputs (pushState p s base 13) base head key dest msg out flag
    BodyReplay linked base stop s (entryTrace linked p s base head key dest msg out flag) t ∧
    t.regs.get? .PC = some (sitePC linked base 23) ∧ Frame p s t ∧
    Preflight p t head msg out flag n message cap := by
  let a := pushState p s base 13
  obtain ⟨run,pc,_,frame⟩ := setup entry
  have loaded := (saved_read frame data.flagAway).trans data.loadFlag
  obtain ⟨first,next,kept⟩ := input_path frame (fun _ h => ready_after_save entry h) data.readFlag pc
    ((saved_arg p s base 13 .x10 (by decide)).trans data.arg0)
    ((saved_arg p s base 13 .x11 (by decide)).trans data.arg1)
    ((saved_arg p s base 13 .x12 (by decide)).trans data.arg2)
    ((saved_arg p s base 13 .x13 (by decide)).trans data.arg3)
    ((saved_arg p s base 13 .x14 (by decide)).trans data.arg4) loaded
  obtain ⟨header,_,_,source,output,code,initial,_⟩ := input_abi a base head key dest msg out flag
  exact ⟨run.append first,next,kept,initial,code,header,source,output,
    fun hs => data.readCount hs _ kept,
    fun hs => (saved_read kept (data.countAway hs)).trans (data.loadCount hs),
    fun h => data.readMsg h _ kept,
    fun h => (saved_read kept (data.msgAway h)).trans (data.loadMsg h),
    data.readCap _ kept,(saved_read kept data.capAway).trans data.loadCap⟩

end Discv5.PacketEncode.RISCV64
