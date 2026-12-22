import ImportedProofs.Secp256k1Sign.StepEntryPathRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

def fieldPath (load : Word → Word) (a size : Word) (t : Tag) :=
  match t with
  | .datagram => packetPath size (load (a+48)) (load (a+24))
  | .addNode => nodePath size (load (a+16))
  | .endpoint => endpointPath (load (a+24)) (load (a+16))
  | .entry => entryPath size (load (a+16)) (load (a+40))
  | .lookup | .opened => [ordinary (finishSimple t)]

theorem simple_path (s : CPU) (base : Word) (t : Tag) (simple : t = .lookup ∨ t = .opened)
    (pc : s.pc = base + BitVec.ofNat 64 (fieldOffset t)) :
    Probed s (execute ([ordinary (finishSimple t)]) s) base (.localResult true) := by
  refine ⟨?_,⟨⟨rfl,rfl,rfl,fun _ _ _ => rfl⟩,rfl,rfl⟩⟩
  change s.pc + BitVec.ofNat 64 (348 - fieldOffset t) = _
  rw [pc,BitVec.add_assoc]
  rcases simple with rfl | rfl <;> rfl

theorem fields_effect (s : CPU) (base : Word) (t : Tag)
    (pc : s.pc = base + BitVec.ofNat 64 (fieldOffset t))
    (fits : t.minimum ≤ (s.reg 6).toNat) :
    Probed s (execute (fieldPath (s.mem.read64) (s.reg 22) (s.reg 6) t) s)
      base (t.fields (s.mem.read64) (s.reg 22) (s.reg 6).toNat) := by
  cases t with
  | datagram =>
    rw [packet_fields _ _ _ fits]
    exact packet_path s base pc
  | addNode =>
    rw [node_fields _ _ _ fits]
    exact node_path s base pc
  | lookup => exact simple_path s base .lookup (.inl rfl) pc
  | endpoint =>
    rw [endpoint_fields]
    exact endpoint_path s base pc
  | entry =>
    rw [entry_fields _ _ _ fits]
    exact entry_path s base pc
  | opened => exact simple_path s base .opened (.inr rfl) pc

end Discv5.Step.RISCV64
