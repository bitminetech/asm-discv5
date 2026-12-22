import ImportedProofs.Secp256k1Sign.DatagramRetain
import ImportedProofs.Secp256k1Sign.DatagramHandedRISCV64

namespace Discv5.OnDatagram.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

open LeanRV64D
open Discv5.PacketDecode.RISCV64 (headerBuffer stackBuffer scope ticks)
open Crypto.ARM64.Imported (caller_region_contains_offset)

variable {g : Decoder} {l : LinkLayout} {base sp : Word}
  {b : Buffers} {i : Input} {s t : CPU} {m n : RegisterMachine} {before after : Arm64.Memory}

/-- The child view is scoped to its own arguments. Reconstruct the caller
    view from physical RAM, including the sender outside the child scope. -/
def Viewed (g : Decoder) (m : RegisterMachine) (mem : Arm64.Memory) (p : Word) :=
  (m.mem[(g.layout.backing p).toNat]?).getD 0 = mem.read8 p

theorem Decoded.stored {a : DecodeEntry g (decodeSite l base b sp) i s m}
    {plan ops xs} (run : Decoded a plan ops xs n t) (v : i.Valid)
    (data : Stored b i before) (space : DecodeSpace b (stackBuffer s))
    (mapping : ∀ p, retained b p → Viewed g m before p ∧ Viewed g n after p)
    (unique : ∀ p, retained b p → ∀ q, (scope g.image s i.inbound.size).exclusive q →
      g.layout.backing q = g.layout.backing p → q = p)
    (peer : ∀ p, retained b p → ∀ w, some w ∈ ticks plan 0 ops.length →
      w.physical ≠ g.layout.backing p) :
    Stored b i after := by
  apply data.transfer v
  intro p hp
  have off : ¬ (scope g.image s i.inbound.size).exclusive p := by
    change ¬ ((headerBuffer s).Contains p ∨ (stackBuffer s).Contains p)
    rw [headerBuffer,a.header]
    exact space.outside p hp
  obtain ⟨old,new⟩ := mapping p hp
  unfold Viewed at old new
  rw [← new,← old,run.full.frame.outside]
  rintro (own | ⟨w,hw,hit⟩)
  · obtain ⟨q,writable,eq⟩ := a.context.env.writable _ own
    exact off ((unique p hp q writable eq) ▸ writable)
  · exact peer p hp w hw hit

theorem Decoded.view_header {a : DecodeEntry g (decodeSite l base b sp) i s m}
    {plan ops xs} (run : Decoded a plan ops xs n t)
    (mapping : ∀ j < 1064, Viewed g n after (b.scratch+136+BitVec.ofNat 64 j))
    {d : Delivery} (yes : reference i = some d) :
    HeaderBytes after (b.scratch+136) d.header := by
  apply (run.header yes).preserved _ (PacketDecode.reference_bounds ((delivery i d).mp yes).1)
  intro j hj
  have hit := caller_region_contains_offset (headerBuffer s) a.context.entry.headerAccess.valid j hj
  have observed := (a.context.env.observed _).mpr (.inr (.inl hit))
  have byte := run.full.cursor.view.ram _ observed
  rw [headerBuffer,a.header] at byte
  exact (mapping j hj).symm.trans byte

end Discv5.OnDatagram.RISCV64
