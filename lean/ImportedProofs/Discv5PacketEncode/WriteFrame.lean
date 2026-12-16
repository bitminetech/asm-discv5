import ImportedProofs.Discv5PacketEncode.WireTail

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Crypto.Baseline (Address Region)
open Arm64 (Memory)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Segment (Inside)

set_option maxHeartbeats 2500000

/-- A local store or a copy may update the specified destination. The
    outgoing return slot is also reserved on x86-64. -/
structure WriteFrame (l : Layout) (f : Frame) (image : Address → Prop)
    (m n : Memory) (dst : Region) : Prop where
  valid : dst.Valid
  unchanged : ∀ p, (packetScope l f image).protected p →
    ¬f.childLink.Contains p → ¬dst.Contains p → n.read8 p = m.read8 p

variable {l : Layout} {f : Frame} {image : Address → Prop} {i : Input} {a : Authdata}
    {m n t : Memory} {r d : Region}

theorem SameBytes.disjoint_slices (valid : r.Valid) {u v x y : Nat}
    (lo : u + x ≤ v) (hi : v + y ≤ r.bytes) :
    Region.Disjoint ⟨r.base + BitVec.ofNat 64 u,x⟩ ⟨r.base + BitVec.ofNat 64 v,y⟩ := by
  rintro p ⟨p1,p2⟩
  unfold Region.Valid at valid
  simp only [Region.Contains,BitVec.toNat_add,BitVec.toNat_ofNat] at p1 p2
  omega

namespace WriteFrame

theorem widen (run : WriteFrame l f image m n d) (contain : Inside d r) (valid : r.Valid) :
    WriteFrame l f image m n r :=
  ⟨valid,fun p h link away => run.unchanged p h link (fun hit => away (contain.2 p hit))⟩

theorem join (first : WriteFrame l f image m n d) (second : WriteFrame l f image n t d) :
    WriteFrame l f image m t d :=
  ⟨first.valid,fun p h link away =>
    (second.unchanged p h link away).trans (first.unchanged p h link away)⟩

theorem away (run : WriteFrame l f image m n d) (valid : r.Valid)
    (owned : ∀ p, r.Contains p → (packetScope l f image).protected p)
    (link : r.Disjoint f.childLink) (apart : r.Disjoint d) : SameBytes m n r :=
  ⟨valid,fun p h => run.unchanged p (owned p h)
    (fun hit => link p ⟨h,hit⟩) (fun hit => apart p ⟨h,hit⟩)⟩

theorem stack_slot (run : WriteFrame l f image m n d)
    (v : f.Valid) {j : Fin 8} (other : j ≠ 1) (apart : (f.area j).Disjoint d) :
    SameBytes m n (f.area j) :=
  run.away (v.area_address j).2.1 (fun p h => .inr (.inl ((v.area_address j).2.2 p h)))
    (v.area_disjoint (j := j) (k := 1) other) apart

theorem before_packet (run : WriteFrame l f image m n d)
    (w : Workspace l f i image) {len : Nat} (room : len ≤ l.packet.bytes)
    (apart : (packetPart l len).Disjoint d) : SameBytes m n (packetPart l len) := by
  have fit := Segment.slice (off := 0) (count := len) w.valid.packet.1 (by omega)
  have part : Inside (packetPart l len) l.packet := by
    simpa only [packetPart,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using fit
  exact run.away part.1 (fun p h => .inr (.inr (.inr (part.2 p h))))
    (fun p h => w.packet p ⟨(w.stack.area_address 1).2.2 p h.2,part.2 p h.1⟩) apart

theorem shared (run : WriteFrame l f image m n d) (w : Workspace l f i image)
    (privateDst : ∀ p, d.Contains p → (packetScope l f image).exclusive p)
    (p : Address) (h : (packetScope l f image).shared p) : n.read8 p = m.read8 p :=
  run.unchanged p (.inl h)
    (fun hit => w.stack_shared p ((w.stack.area_address 1).2.2 p hit) h)
    (fun hit => w.separate p (privateDst p hit) h)

theorem inputs (run : WriteFrame l f image m n d) (w : Workspace l f i image)
    (privateDst : ∀ p, d.Contains p → (packetScope l f image).exclusive p)
    (apart : l.inputArea.Disjoint d) : ReadViews m n l := by
  have shared := run.shared w privateDst
  exact ⟨run.away w.valid.inputArea_valid
      (fun p h => .inr (.inr (.inl (l.input_subset p h))))
      (fun p h => w.header p ⟨(w.stack.area_address 1).2.2 p h.2,l.input_subset p h.1⟩) apart,
    ⟨w.valid.destination.1,fun p h => shared p (.inr (.inl h))⟩,
    ⟨w.valid.secret.1,fun p h => shared p (.inr (.inr (.inl h)))⟩,
    ⟨w.valid.message.1,fun p h => shared p (.inr (.inr (.inr h)))⟩⟩

theorem header (run : WriteFrame l f image m n d) (w : Workspace l f i image)
    (privateDst : ∀ p, d.Contains p → (packetScope l f image).exclusive p)
    (apart : l.header.Disjoint d) (sizes : Buffers l i a)
    (ready : HeaderReady m l i a) : HeaderReady n l i a := by
  have same : SameBytes m n l.header :=
    run.away w.valid.header.1 (fun _ h => .inr (.inr (.inl h)))
      (fun p h => w.header p ⟨(w.stack.area_address 1).2.2 p h.2,h.1⟩) apart
  exact ready.preserved w.valid sizes
    (run.inputs w privateDst (fun p h => apart p ⟨l.input_subset p h.1,h.2⟩))
    (same.slice (off := 528) (len := 536) (by simp [Layout.header]))

end WriteFrame

end Discv5.PacketEncode
