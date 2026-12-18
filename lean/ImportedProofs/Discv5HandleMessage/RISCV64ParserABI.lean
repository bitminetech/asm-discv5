import ImportedProofs.Discv5HandleMessage.RISCV64MoveResult

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 1650000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort (readGpr)
open Discv5.Reseed.RISCV64 (VirtualState TranslatedMemory)
open Rlp.RISCV64 (calleeSaved)

theorem parser_abi {s t : Machine} {before after : CPU} {layout : TranslatedMemory}
    (input : VirtualState layout s before) (output : VirtualState layout t after)
    (pc : after.pc = before.reg 1#5)
    (saved : ∀ r ∈ 1#5 :: calleeSaved, after.reg r = before.reg r) :
    OnPong.RISCV64.Returned s t ∧ t.regs.get? .x10 = some (after.reg 10#5) := by
  have same (r : BitVec 5) (h : r ∈ 1#5 :: calleeSaved) : readGpr t r = readGpr s r :=
    (output.regs.gprs r).trans ((congrArg some (saved r h)).trans (input.regs.gprs r).symm)
  have linkEq := input.regs.gprs 1#5
  change (s.regs.get? .x1).map id = _ at linkEq
  simp only [Option.map_id,id_eq] at linkEq
  have ret : t.regs.get? .PC = some (link s) := by
    rw [output.regs.pc,pc,link,linkEq]; rfl
  refine ⟨⟨ret,?_,?_,Prod.ext ?_ ?_⟩,?_⟩
  · have eq := same 2#5 (by decide)
    change (t.regs.get? .x2).map id = (s.regs.get? .x2).map id at eq
    simpa only [Option.map_id] using eq
  · intro j hj
    have choices : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
    rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have eq := same 1#5 (by decide)
      change (t.regs.get? .x1).map id = (s.regs.get? .x1).map id at eq
      simp only [Option.map_id,id_eq] at eq
      exact eq
    · have eq := same 8#5 (by decide)
      change (t.regs.get? .x8).map id = (s.regs.get? .x8).map id at eq
      simp only [Option.map_id,id_eq] at eq
      exact eq
    · have eq := same 9#5 (by decide)
      change (t.regs.get? .x9).map id = (s.regs.get? .x9).map id at eq
      simp only [Option.map_id,id_eq] at eq
      exact eq
    · have eq := same 18#5 (by decide)
      change (t.regs.get? .x18).map id = (s.regs.get? .x18).map id at eq
      simp only [Option.map_id,id_eq] at eq
      exact eq
    · have eq := same 19#5 (by decide)
      change (t.regs.get? .x19).map id = (s.regs.get? .x19).map id at eq
      simp only [Option.map_id,id_eq] at eq
      exact eq
    · have eq := same 20#5 (by decide)
      change (t.regs.get? .x20).map id = (s.regs.get? .x20).map id at eq
      simp only [Option.map_id,id_eq] at eq
      exact eq
    · have eq := same 21#5 (by decide)
      change (t.regs.get? .x21).map id = (s.regs.get? .x21).map id at eq
      simp only [Option.map_id,id_eq] at eq
      exact eq
    · have eq := same 22#5 (by decide)
      change (t.regs.get? .x22).map id = (s.regs.get? .x22).map id at eq
      simp only [Option.map_id,id_eq] at eq
      exact eq
    · have eq := same 23#5 (by decide)
      change (t.regs.get? .x23).map id = (s.regs.get? .x23).map id at eq
      simp only [Option.map_id,id_eq] at eq
      exact eq
    · have eq := same 24#5 (by decide)
      change (t.regs.get? .x24).map id = (s.regs.get? .x24).map id at eq
      simp only [Option.map_id,id_eq] at eq
      exact eq
    · have eq := same 25#5 (by decide)
      change (t.regs.get? .x25).map id = (s.regs.get? .x25).map id at eq
      simp only [Option.map_id,id_eq] at eq
      exact eq
    · have eq := same 26#5 (by decide)
      change (t.regs.get? .x26).map id = (s.regs.get? .x26).map id at eq
      simp only [Option.map_id,id_eq] at eq
      exact eq
    · have eq := same 27#5 (by decide)
      change (t.regs.get? .x27).map id = (s.regs.get? .x27).map id at eq
      simp only [Option.map_id,id_eq] at eq
      exact eq
  · have eq := same 3#5 (by decide)
    change (t.regs.get? .x3).map id = (s.regs.get? .x3).map id at eq
    simp only [Option.map_id,id_eq] at eq
    exact eq
  · have eq := same 4#5 (by decide)
    change (t.regs.get? .x4).map id = (s.regs.get? .x4).map id at eq
    simp only [Option.map_id,id_eq] at eq
    exact eq
  · have value := output.regs.gprs 10#5
    change (t.regs.get? .x10).map id = _ at value
    simpa only [Option.map_id] using value

end Discv5.HandleMessage.RISCV64
