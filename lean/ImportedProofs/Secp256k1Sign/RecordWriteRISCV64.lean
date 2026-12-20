import ImportedProofs.Secp256k1Sign.RecordBuffer
import ImportedProofs.Secp256k1Sign.RecordLinkRISCV64
import ImportedProofs.Secp256k1Sign.RecordHeaderRISCV64
import ImportedProofs.Secp256k1Sign.RecordReadRISCV64

namespace Discv5.RecordBuild.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Discv5.StoreBE.RISCV64 (Placement patchRAM outputMemory)
open private Discv5.Reseed.RISCV64.writeViewByte from ImportedProofs.Discv5ReseedRISCV64.LinuxView

set_option maxRecDepth 25000
set_option maxHeartbeats 1500000

def Exclusive (layout : TranslatedMemory) (p : Addr) (n : Nat) :=
  ∀ i < n, ∀ q, layout.observed q →
    layout.backing q = layout.backing (p + BitVec.ofNat 64 i) → q = p + BitVec.ofNat 64 i

variable {layout : TranslatedMemory} {s t : RegisterMachine} {m : Memory}
    {base p : Addr} {l : LinkLayout} {a : Placement} {b : Copy.RISCV64.Placement}

theorem Exclusive.tail {n : Nat} (h : Exclusive layout p (n+1)) :
    Exclusive layout (p+1) n := by
  intro i fit q seen
  have grant := h (1 + i) (by omega) q seen
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at grant
  exact grant

theorem store_projection (bytes : Bytes) (view : layout.Agrees s m)
    (mapping : ∀ q, a.physical q = layout.backing q)
    (exclusive : Exclusive layout p bytes.length) :
    layout.Agrees (outputMemory a s p bytes) (m.writeBytes p bytes) := by
  induction bytes generalizing p s m with
  | nil => exact view
  | cons x xs ih =>
    rw [outputMemory, Arm64.Memory.writeBytes]
    apply ih _ exclusive.tail
    have here := exclusive 0 (by simp)
    simp only [BitVec.add_zero] at here
    rw [mapping]
    exact Discv5.Reseed.RISCV64.writeViewByte layout s.mem m view p (layout.backing p) x rfl here

def storeLayout (b : Copy.RISCV64.Placement) : Placement :=
  ⟨b.physical,b.executable,b.writable,b.ordinary⟩

theorem copy_projection (bytes : Bytes) (view : layout.Agrees s m)
    (mapping : ∀ q, b.physical q = layout.backing q)
    (exclusive : Exclusive layout p bytes.length) :
    layout.Agrees (Copy.RISCV64.outputMemory b s p bytes) (m.writeBytes p bytes) := by
  have eq (u : RegisterMachine) (addr : Addr) (xs : Bytes) :
      Copy.RISCV64.outputMemory b u addr xs = outputMemory (storeLayout b) u addr xs := by
    induction xs generalizing u addr with
    | nil => rfl
    | cons x xs ih => exact ih _ _
  rw [eq]
  exact store_projection _ view mapping exclusive

theorem EncodedSequence.project {x : Input} {trace}
    (run : EncodedSequence a l x s t trace)
    (view : layout.Agrees s m) (mapping : ∀ q, a.physical q = layout.backing q)
    (ptr : RLPUInt.RISCV64.pointer s = p)
    (exclusive : Exclusive layout p (prefixBytes x 0).length) :
    layout.Agrees t (m.writeBytes p (prefixBytes x 0)) ∧
      Buffer (m.writeBytes p (prefixBytes x 0)) p (prefixBytes x 0) := by
  refine ⟨?_, Copy.ARM64.read_written _ _ _ ?_⟩
  · intro q h
    rw [run.memory,ptr]
    exact store_projection _ view mapping exclusive q h
  · rw [prefix_zero]
    exact Nat.le_trans (RLPUInt.reference_bound _) (by decide)

theorem EncodedHeader.project {len : BitVec 64} {trace}
    (run : EncodedHeader a base len s t trace)
    (view : layout.Agrees s m) (mapping : ∀ q, a.physical q = layout.backing q)
    (ptr : RLPHeader.RISCV64.pointer s = p)
    (exclusive : Exclusive layout p (RLPHeader.reference len 0xc0).length) :
    let h := RLPHeader.reference len 0xc0
    layout.Agrees t (m.writeBytes p h) ∧ Buffer (m.writeBytes p h) p h := by
  refine ⟨?_, Copy.ARM64.read_written _ _ _ (Nat.le_trans (RLPHeader.reference_bound _ _) (by decide))⟩
  intro q h
  rw [run.memory,ptr]
  exact store_projection _ view mapping exclusive q h

theorem EncodedField.project {xs : List UInt8} {front : Bytes} {trace}
    (run : EncodedField b base xs s t trace)
    (view : layout.Agrees s m) (mapping : ∀ q, b.physical q = layout.backing q)
    (prev : Buffer m p front) (fit : front.length + (field xs).length ≤ 2^64)
    (ptr : RLPBytes.RISCV64.pointer s = p + BitVec.ofNat 64 front.length)
    (exclusive : Exclusive layout (p + BitVec.ofNat 64 front.length) (field xs).length) :
    let after := m.writeBytes (p + BitVec.ofNat 64 front.length) (field xs)
    layout.Agrees t after ∧ Buffer after p (front ++ field xs) := by
  refine ⟨?_,prev.append fit⟩
  intro q h
  rw [run.memory,ptr]
  exact copy_projection _ view mapping exclusive q h

end Discv5.RecordBuild.RISCV64
