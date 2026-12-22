import ImportedProofs.Secp256k1Sign.InitBadReadyARM64

namespace Discv5.Init.ARM64.Example

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Crypto.Secp256k1.PublicKey.ARM64 (Image imagesAt)
open RecordBuild.Change (window)

set_option maxRecDepth 56000
set_option maxHeartbeats 4200000

open Crypto.HMACSHA256.ARM64 (writeWords_canRead)

variable {u v : State} {tr : StartTrace}

theorem saved_cells (h : Started plan cpu u v config tr)
    (q : Address) (hi : 919664 ≤ q.toNat) :
    v.mem.cells q = (startCPU cpu).mem.cells q := by
  obtain ⟨g,done⟩ := h.stage
  obtain ⟨_,_,run⟩ := h.key
  have entry := g.entry launch.stage.sitePC
  have pos := ZeroRun.resume (r := g) done launch.stage.sitePC
  have mem : (atKey u).mem = u.mem := (At.key_call pos).2.1
  have kept := (_root_.ARM64.discv5_zero.equal.memorySafety _ _ _ entry done.1).2.1 q
    (apart (.inr hi))
  apply Eq.trans (run.frame q ?_)
  · change (atKey u).mem.cells q = _
    rw [mem]
    exact kept
  change ¬ ((Crypto.HMACSHA256.stackRegion (atKey u).sp 1312).Contains q ∨
    (⟨(atKey u).readReg64 .x1,33⟩ : Crypto.Baseline.Region).Contains q)
  rw [h.site.sitePC.stack,h.site.dst]
  change ¬ ((916192 ≤ q.toNat ∧ q.toNat < 917504) ∨ (917600 ≤ q.toNat ∧ q.toNat < 917633))
  omega

theorem saved_read (i : Fin 12) :
    (startCPU cpu).mem.canRead (919664#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  have allSlots : ∀ j : Fin 12, ram.canRead (919664#64 + BitVec.ofNat 64 (8 * j.val)) 8 = true :=
    by decide +kernel
  rw [startCPU,(open_frame cpu saved).memory]
  exact writeWords_canRead _ _ _ 12 _ _ (allSlots i)

theorem exit_access (h : Started plan cpu u v config tr) : ExitAccess (rejectState v) := by
  obtain ⟨closed,mem⟩ := key_invalid h.result.pos h.result.result invalid
  have sp : (rejectState v).sp = 917504 := closed.stack
  constructor
  · rw [sp]; decide
  intro i
  rw [sp]
  change (runDecoded keyTest v).mem.canRead (919664#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  rw [mem]
  apply Eq.trans _ (saved_read i)
  apply canRead_cells_eq
  intro j hj
  apply saved_cells h
  rw [BitVec.toNat_add_of_lt,location (by omega)]
  · omega
  · rw [location (by omega),BitVec.toNat_ofNat]
    omega

end Discv5.Init.ARM64.Example
