import ImportedProofs.Secp256k1Sign.StepEntryPathX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

def fieldPath (load : Word → Word) (a size : Word) (t : Tag) :=
  match t with
  | .datagram => packetPath size (load (a+48)) (load (a+24))
  | .addNode => nodePath size (load (a+16))
  | .endpoint => endpointPath (load (a+24)) (load (a+16))
  | .entry => entryPath size (load (a+16)) (load (a+40))
  | .lookup | .opened => [finishSimple t]

theorem simple_path (s : Cpu) (base : Word) (t : Tag) (simple : t = .lookup ∨ t = .opened)
    (pc : s.rip = base + BitVec.ofNat 64 (fieldOffset t))
    (live : s.ms = none)
    (ok : canonical (base+478) = true) :
    Probed s (execute ([finishSimple t]) s) base (.localResult true) := by
  rw [show execute [finishSimple t] s = _ from finish_effect s base t simple pc live ok]
  exact ⟨rfl,⟨⟨live,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩⟩

theorem fields_effect (s : Cpu) (base : Word) (t : Tag)
    (pc : s.rip = base + BitVec.ofNat 64 (fieldOffset t))
    (fits : t.minimum ≤ (s.regs.rdx).toNat)
    (live : s.ms = none)
    (bad : canonical (base+710) = true)
    (ok : canonical (base+478) = true)
    (port : canonical (base+314) = true) :
    Probed s (execute (fieldPath (s.mem.readSize .q) (position s) (s.regs.rdx) t) s)
      base (t.fields (s.mem.readSize .q) (position s) (s.regs.rdx).toNat) := by
  cases t with
  | datagram =>
    rw [packet_fields _ _ _ fits]
    exact packet_path s base pc live bad ok
  | addNode =>
    rw [node_fields _ _ _ fits]
    exact node_path s base pc live bad ok
  | lookup => exact simple_path s base .lookup (.inl rfl) pc live ok
  | endpoint =>
    rw [endpoint_fields]
    exact endpoint_path s base pc live bad ok port
  | entry =>
    rw [entry_fields _ _ _ fits]
    exact entry_path s base pc live bad
  | opened => exact simple_path s base .opened (.inr rfl) pc live ok

end Discv5.Step.X86_64
