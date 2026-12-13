import ImportedProofs.Secp256k1Verify.RISCV64.RZeroPath
import Mathlib.Tactic.IntervalCases

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay checkFragment)
open Crypto.P256.ModPow.RISCV64 (Readable Writable run read_word_of_agreement)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside write64_byte)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (Readable.slice Writable.replay)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

def published (u : CPU) := run publish u
def finished (u : CPU) := run leaveFrame (published u)
def publishTrace (u : CPU) := observations publish u ++ observations leaveFrame (published u)

structure Finished (s u out : CPU) : Prop where
  pc : out.pc = s.reg 1
  stack : out.reg 2 = s.reg 2
  registers : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  status : out.reg 10 = 0#64
  resultWord : out.mem.read64 (s.reg 13) = u.reg 21
  memory : ∀ p, ¬ (destination s).Contains p → out.mem.cells p = u.mem.cells p

-- The byte-level reconstruction follows the pinned RISC-V stack-save proof.
private theorem read64_write64 (m : Arm64.Memory) (p v : Addr) :
    (m.write64 p v).read64 p = v := by
  unfold Arm64.Memory.read64
  have digit (i : Fin 8) := write64_byte m p v i
  rw [digit ⟨0, by decide⟩, digit ⟨1, by decide⟩, digit ⟨2, by decide⟩, digit ⟨3, by decide⟩,
    digit ⟨4, by decide⟩, digit ⟨5, by decide⟩, digit ⟨6, by decide⟩, digit ⟨7, by decide⟩]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  repeat' first
    | rw [BitVec.getLsbD_append]
    | rw [BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp (config := { decide := true })

theorem Entry.publish_and_leave {s u : CPU} {pre : List (List Access)} (h : Entry s)
    (first : Replay (images s.pc) s pre u)
    (pc : u.pc = s.pc + 0x70e#64) (sp : u.reg 2 = s.reg 2 - 944#64)
    (destinationReg : u.reg 20 = s.reg 13)
    (saved : ∀ i : Fin 13, u.mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) = s.reg (frameSlot i.val).register) :
    Replay (images s.pc) u (publishTrace u) (finished u) ∧ Finished s u (finished u) := by
  let v := published u
  have pub : Published u v := publish_effect u
  have kept (p : Addr) (outside : ¬ (destination s).Contains p) : v.mem.cells p = u.mem.cells p := by
    rw [pub.memory, destinationReg]
    exact write64_cells_outside _ _ _ _ (caller_outside_delta (destination s) h.outputWrite.extent p outside)
  have sp' : v.reg 2 = s.reg 2 - 944#64 := (pub.saved 2 (by decide)).trans sp
  have pc' : v.pc = s.pc + 0x714#64 := by rw [pub.pc, pc, BitVec.add_assoc]; rfl
  have saved' (i : Fin 13) :
      v.mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) = s.reg (frameSlot i.val).register := by
    have read := Readable.slice h.stackRead 1824 104 (by decide) (by decide : 1824 + 104 ≤ 1936)
    have matchBytes (p : Addr) (hit : (saveArea s).Contains p) : v.mem.cells p = u.mem.cells p :=
      kept p (fun changed => h.stackOutput p
        ⟨regionSlice_inside _ 1824 104 h.stackRead.extent (by change _ ≤ 1936; decide) p hit, changed⟩)
    have result := read_word_of_agreement u.mem v.mem (saveArea s) read.extent matchBytes
      (8 * i.val) (by change _ ≤ 104; have := i.isLt; omega)
    rw [save_base] at result
    exact result.trans (saved i)
  have permission : (Access.write (u.reg 20) .double).permitted u.mem = true := by
    rw [destinationReg]
    have writable := Writable.replay h.outputWrite first
    have word := writable.window 0 (by decide) (by change 0 + 8 ≤ 8; decide)
    simpa [destination] using word
  have data : Crypto.X25519.Invert.RISCV64.DataGrants publish u := by
    change (true && (Access.write (u.reg 20 + 0#64) .double).permitted u.mem && true) = true ∧ _
    exact ⟨by simpa using permission, by constructor <;> trivial⟩
  have publishChecked : checkFragment (images s.pc) .verify 0x70e publish = true := publish_sites.2.1
  have pRun := wrapper_replay publishChecked pc (first.keeps_code h.loaded)
    (first.keeps_exec (h.executable .verify)) data
  have through := first.append pRun
  have qRun := wrapper_replay (wrapper_paths s.pc).2.2.2 pc' (through.keeps_code h.loaded)
    (through.keeps_exec (h.executable .verify)) (h.return_grants through sp')
  have just := leave_effect s v sp' h.linkEven saved'
  refine ⟨pRun.append qRun, ⟨just.pc, just.stack, just.restored, just.result.trans pub.value, ?_, ?_⟩⟩
  · unfold finished
    rw [just.memory, pub.memory, destinationReg, read64_write64]
  · intro p outside
    unfold finished
    rw [just.memory]
    exact kept p outside

end Discv5.Imported.Secp256k1Verify.RISCV64
