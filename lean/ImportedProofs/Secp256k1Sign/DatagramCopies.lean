import ImportedProofs.Secp256k1Sign.DatagramSource

namespace Discv5.OnDatagram

open Arm64 (Memory)
open OnWhoareyou (Copied)
open RecordBuild.Change (window)
open Crypto.ARM64.Imported (read8_write64_outside_ne)

set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
attribute [local irreducible] Memory.read8 Memory.read64 Memory.write64

variable {b : Buffers} {i : Input} {pa : Word → Word} {m n u t : Memory}

/-- A return-address push may intervene between the local stores and
    the copy. Only bytes required by the second call must agree. -/
def StagedView (b : Buffers) (i : Input) (m n : Memory) :=
  ∀ p, source b i p ∨ retained b p → n.read8 p = m.read8 p

theorem StagedView.push (m : Memory) (ptr ret : Word)
    (off : ∀ p, source b i p ∨ retained b p → ∀ j : Fin 8, p ≠ ptr + BitVec.ofNat 64 j.val) :
    StagedView b i m (m.write64 ptr ret) :=
  fun p hp => read8_write64_outside_ne _ _ _ _ (off p hp)

theorem CopySpace.both (space : CopySpace b i pa) (valid : i.Valid)
    (data : Encoded b i m.read8)
    (first : Copied pa m.read8 n.read8 (b.scratch+32) (b.event+16) 32)
    (view : StagedView b i (packetMemory (normalize n b.scratch) b) u)
    (second : Copied pa u.read8 t.read8 (b.scratch+8104) (b.event+56) i.packet.size) :
    Stored b i t := by
  obtain ⟨payload,sender⟩ := space.normalized data first
  have pre := (staged payload space.count valid).1
  refine space.complete valid ((space.packet payload).transfer (fun p hp => view p (.inl hp)))
    ?_ (pre.preserved ?_) second
  · intro k
    refine (view _ (.inr ?_)).trans (sender.prefix k)
    exact ⟨32+k.val,by rw [BitVec.ofNat_add,← BitVec.add_assoc]; rfl,.inl (by omega)⟩
  · intro j hj
    apply view
    exact .inr ⟨8080+j,by rw [BitVec.ofNat_add,← BitVec.add_assoc]; rfl,.inr (by omega)⟩

end Discv5.OnDatagram
