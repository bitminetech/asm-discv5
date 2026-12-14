import ImportedProofs.Discv5ChallengeNew.RISCV64.FindRun

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Baseline (Region)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.NodeFind.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite Populated present_of_view)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement} {linked : LinkedImage}
  {s current : CPU} {initial m : RegisterMachine}

def lookupBase (linked : LinkedImage) := nodeFindBase (wrappedAddress linked)

structure FindImages (linked : LinkedImage) (s : CPU) : Prop where
  caller : ∀ i < Discv5.NodeFind.RISCV64.image.length,
    s.mem.read8 (lookupBase linked + BitVec.ofNat 64 i) = Discv5.NodeFind.RISCV64.image[i]!.toBitVec
  child : ∀ i < Discv5.Model.ByteEqual.RISCV64.linkedBytes.length,
    s.mem.read8 (target (lookupBase linked) + BitVec.ofNat 64 i) =
      Discv5.Model.ByteEqual.RISCV64.linkedBytes[i]!

structure FindArgs (linked : LinkedImage) (s current : CPU) : Prop where
  pc : current.pc = lookupBase linked
  returnPC : current.reg 1 = resumePC linked 6
  sp : current.reg 2 = frame s
  context : current.reg 10 = s.reg 10
  needle : current.reg 11 = s.reg 10 + 176#64

structure FindPlatform (linked : LinkedImage) (s : CPU) (p : Placement) (initial : RegisterMachine)
    (ordinary : Addr → Prop) : Prop where
  backing : ordinary = p.ordinary
  source : (s.reg 10 + 8#64).toNat % 8 = 0
  executable : p.executable (resumePC linked 6)
  ram : ∀ m, SystemRegistersAgree initial m → RAMFrame ordinary initial m →
    stackPointer m = frame s → Discv5.NodeFind.RISCV64.scratch m = s.reg 10 →
    needle m = s.reg 10 + 176#64 → statePointer p m = cpuRoot s →
    Boundary p m (lookupBase linked)

theorem find_saved (state : VirtualState layout m current) :
    ∀ i < 13, ∃ value, savedGpr m i = some value := by
  intro i hi
  rcases i with _ | i
  · have reg := state.regs.gprs 1
    change (m.regs.get? .x1).map id = some (current.reg 1#5) at reg
    simp only [Option.map_id, id_eq] at reg
    exact ⟨_, reg⟩
  rcases i with _ | i
  · have reg := state.regs.gprs 8
    change (m.regs.get? .x8).map id = some (current.reg 8#5) at reg
    simp only [Option.map_id, id_eq] at reg
    exact ⟨_, reg⟩
  rcases i with _ | i
  · have reg := state.regs.gprs 9
    change (m.regs.get? .x9).map id = some (current.reg 9#5) at reg
    simp only [Option.map_id, id_eq] at reg
    exact ⟨_, reg⟩
  rcases i with _ | i
  · have reg := state.regs.gprs 18
    change (m.regs.get? .x18).map id = some (current.reg 18#5) at reg
    simp only [Option.map_id, id_eq] at reg
    exact ⟨_, reg⟩
  rcases i with _ | i
  · have reg := state.regs.gprs 19
    change (m.regs.get? .x19).map id = some (current.reg 19#5) at reg
    simp only [Option.map_id, id_eq] at reg
    exact ⟨_, reg⟩
  rcases i with _ | i
  · have reg := state.regs.gprs 20
    change (m.regs.get? .x20).map id = some (current.reg 20#5) at reg
    simp only [Option.map_id, id_eq] at reg
    exact ⟨_, reg⟩
  rcases i with _ | i
  · have reg := state.regs.gprs 21
    change (m.regs.get? .x21).map id = some (current.reg 21#5) at reg
    simp only [Option.map_id, id_eq] at reg
    exact ⟨_, reg⟩
  rcases i with _ | i
  · have reg := state.regs.gprs 22
    change (m.regs.get? .x22).map id = some (current.reg 22#5) at reg
    simp only [Option.map_id, id_eq] at reg
    exact ⟨_, reg⟩
  rcases i with _ | i
  · have reg := state.regs.gprs 23
    change (m.regs.get? .x23).map id = some (current.reg 23#5) at reg
    simp only [Option.map_id, id_eq] at reg
    exact ⟨_, reg⟩
  rcases i with _ | i
  · have reg := state.regs.gprs 24
    change (m.regs.get? .x24).map id = some (current.reg 24#5) at reg
    simp only [Option.map_id, id_eq] at reg
    exact ⟨_, reg⟩
  rcases i with _ | i
  · have reg := state.regs.gprs 25
    change (m.regs.get? .x25).map id = some (current.reg 25#5) at reg
    simp only [Option.map_id, id_eq] at reg
    exact ⟨_, reg⟩
  rcases i with _ | i
  · have reg := state.regs.gprs 26
    change (m.regs.get? .x26).map id = some (current.reg 26#5) at reg
    simp only [Option.map_id, id_eq] at reg
    exact ⟨_, reg⟩
  rcases i with _ | i
  · have reg := state.regs.gprs 27
    change (m.regs.get? .x27).map id = some (current.reg 27#5) at reg
    simp only [Option.map_id, id_eq] at reg
    exact ⟨_, reg⟩
  omega

theorem find_layout (linked : LinkedImage) :
    (lookupBase linked).toNat % 4 = 0 ∧ (callerCode (lookupBase linked)).Valid ∧
    (calleeCode (lookupBase linked)).Valid ∧ 6832 ≤ (lookupBase linked).toNat ∧
    (calleeCode (lookupBase linked)).base.toNat + (calleeCode (lookupBase linked)).size ≤
      (callerCode (lookupBase linked)).base.toNat ∧
    (resumePC linked 6).toNat % 2 = 0 ∧
    (callerCode (lookupBase linked)).base.toNat + (callerCode (lookupBase linked)).size ≤
      (resumePC linked 6).toNat ∧
    (resumePC linked 6).toNat = (wrappedAddress linked).toNat + 172 := by
  unfold Region.Valid
  cases linked <;> decide +kernel

theorem find_loaded (entry : Entry layout ordinary p linked s initial)
    (images : FindImages linked s) (state : VirtualState layout m current)
    (resources : StageResources linked s current) :
    Loaded p m (lookupBase linked) ∧
    Discv5.Model.ByteEqual.RISCV64.ImageMapped (view p m) (target (lookupBase linked)) := by
  obtain ⟨_, caller, child, _⟩ := find_layout linked
  have immutable (r : Region) (listed : r ∈ codeLoans linked) (valid : r.Valid) (i : Nat) (fits : i < r.size) :
      (view p m).byteAt (r.base + BitVec.ofNat 64 i) = s.mem.read8 (r.base + BitVec.ofNat 64 i) := by
    have loan := loanAt (r := r) (spans := readLoans linked s) (by simp [readLoans, listed]) valid fits
    obtain ⟨part, member, hit⟩ := loan
    have seen := entry.observes _ ⟨part, List.mem_append_left _ member, hit⟩
    exact ((native_inputs state entry.mapping).2.2 _ seen).trans (resources.readOnly _ ⟨part, member, hit⟩)
  constructor
  · intro i within
    apply Eq.trans _ (images.caller i within)
    exact immutable _ (by simp [codeLoans, lookupBase]) caller i (by change i < 118 at within; change i < 120; omega)
  · intro i within
    apply Eq.trans _ (images.child i within)
    exact immutable _ (by simp [codeLoans, lookupBase]) child i (by change i < 34 at within; change i < 36; omega)

end Discv5.ChallengeNew.RISCV64
