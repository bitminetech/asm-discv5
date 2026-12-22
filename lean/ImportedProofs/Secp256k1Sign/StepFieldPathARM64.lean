import ImportedProofs.Secp256k1Sign.StepEntryPathARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

def fieldPath (load : Word → Word) (a size : Word) (t : Tag) :=
  match t with
  | .datagram => packetPath size (load (a+48)) (load (a+24))
  | .addNode => nodePath size (load (a+16))
  | .endpoint => endpointPath (load (a+24)) (load (a+16))
  | .entry => entryPath size (load (a+16)) (load (a+40))
  | .lookup | .opened => finishSimple t

theorem simple_path (s : State) (base : Word) (t : Tag) (simple : t = .lookup ∨ t = .opened)
    (pc : s.pc = base + BitVec.ofNat 64 (fieldOffset t)) :
    Probed s (runDecoded (finishSimple t) s) base (.localResult true) := by
  refine ⟨?_,⟨⟨rfl,rfl,rfl,fun _ _ => rfl⟩,rfl,rfl⟩⟩
  change s.pc + BitVec.ofNat 64 (444 - fieldOffset t) = _
  rw [pc,BitVec.add_assoc]
  rcases simple with rfl | rfl <;> rfl

theorem fields_effect (s : State) (base : Word) (t : Tag)
    (pc : s.pc = base + BitVec.ofNat 64 (fieldOffset t))
    (fits : t.minimum ≤ (s.readReg64 .x10).toNat)
    (read : ∀ j : Nat, j+8 ≤ (s.readReg64 .x10).toNat → j%8 = 0 →
      s.mem.canRead (position s + BitVec.ofNat 64 j) 8 = true) :
    Probed s (runDecoded (fieldPath (s.mem.read64) (position s) (s.readReg64 .x10) t) s)
      base (t.fields (s.mem.read64) (position s) (s.readReg64 .x10).toNat) := by
  cases t with
  | datagram =>
    rw [packet_fields _ _ _ fits]
    exact packet_path s base pc (read 48 fits (by decide)) (read 24 (by exact le_trans (by decide : 32 ≤ 56) fits) (by decide))
  | addNode =>
    rw [node_fields _ _ _ fits]
    exact node_path s base pc (read 16 fits (by decide))
  | lookup => exact simple_path s base .lookup (.inl rfl) pc
  | endpoint =>
    rw [endpoint_fields]
    have enough : 48 ≤ (s.readReg64 .x10).toNat := fits
    exact endpoint_path s base pc (read 24 (by omega) (by decide)) (read 16 (by omega) (by decide))
  | entry =>
    rw [entry_fields _ _ _ fits]
    have enough : 48 ≤ (s.readReg64 .x10).toNat := fits
    exact entry_path s base pc (read 16 (by omega) (by decide)) (read 40 fits (by decide))
  | opened => exact simple_path s base .opened (.inr rfl) pc

end Discv5.Step.ARM64
