import ImportedProofs.Discv5SendWhoareyouRISCV64.SendQueueReturn

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.SendPacket.RISCV64
open Discv5.Action.RISCV64 (bufferLoan capacity used available)
open Discv5.RISCV64.LinuxRAM

set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

theorem queue_loan {layout : TranslatedMemory} {p : Placement} {child : RegisterMachine}
    {base : Addr} (mapping : ∀ a, p.physical a = layout.backing a)
    (observed : ∀ a, Protected p child base a → layout.observed a) :
    QueuePeerLoan p child base layout p.ordinary :=
  ⟨fun peer => peer.writable, fun peer a hit => (mapping a).symm ▸ peer.apart a (observed a hit)⟩

theorem publish_congr {p : Placement} {child out final : RegisterMachine}
    {actual : Nat} {base : Addr} {r : SendPacket.Send}
    (entry : Entry p actual child base) (fits : Fits p child)
    (size : r.packet.size = packetLength p child)
    (same : ∀ a, (bufferLoan p child).Contains a →
      (view p final).byteAt a = (view p out).byteAt a)
    (writes : Published p child r out) : Published p child r final := by
  have equal (i : Nat) (h : i < SendPacket.length (packetLength p child)) :=
    same _ (action_in_buffer entry fits (.inl (output_inside entry fits h)))
  have shifted (off i : Nat) (h : off + i < SendPacket.length (packetLength p child)) :
      (view p final).byteAt ((outputRegion p child).base + BitVec.ofNat 64 off + BitVec.ofNat 64 i) =
      (view p out).byteAt ((outputRegion p child).base + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact equal _ h
  have room := rounded_ge (packetLength p child)
  unfold SendPacket.dataOffset at room
  obtain ⟨count, header, endpoint, len, packet, padding⟩ := writes
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Eq.trans (Discv5.CandidateInsert.RISCV64.mappedBytes_congr_at
      (n := view p out) _ 8 ?_) count
    intro i hi
    exact same _ (action_in_buffer entry fits (.inr (count_inside entry hi)))
  · intro i hi
    unfold SendPacket.endpointOffset at hi
    exact (equal i (by omega)).trans (header i hi)
  · intro i
    exact (shifted SendPacket.endpointOffset i.val
      (by unfold SendPacket.endpointOffset; omega)).trans (endpoint i)
  · refine Eq.trans (Discv5.CandidateInsert.RISCV64.mappedBytes_congr_at
      (n := view p out) _ 8 ?_) len
    intro i hi
    exact shifted SendPacket.lengthOffset i (by unfold SendPacket.lengthOffset; omega)
  · intro i hi
    exact (shifted SendPacket.dataOffset i
      (by unfold SendPacket.dataOffset; omega)).trans (packet i hi)
  · intro i lo hi
    exact (equal i hi).trans (padding i lo hi)

/-- The result as read from the final Sail RAM. Only the caller's buffer is
    compared, since the peer can update unrelated ordinary RAM at any step. -/
def ReturnedQueue (p : Placement) (child final : RegisterMachine) (challenge : Challenge) : Prop :=
  match reference (capacity p child) (used p child) challenge with
  | none => ∀ a, (bufferLoan p child).Contains a → (view p final).byteAt a = (view p child).byteAt a
  | some r => Published p child r final ∧
      ∀ a, (bufferLoan p child).Contains a → ¬outputPhysical p child (p.physical a) →
        (view p final).byteAt a = (view p child).byteAt a

theorem returned_publication {layout : TranslatedMemory} {p : Placement}
    {child out final : RegisterMachine} {actual : Nat} {base : Addr}
    {current returned : CPU} {challenge : Challenge}
    (entry : Entry p actual child base)
    (inputs : Inputs p child challenge.destination challenge.padding challenge.wireBytes)
    (mapping : ∀ a, p.physical a = layout.backing a)
    (observe : ∀ a, (bufferLoan p child).Contains a → layout.observed a)
    (result : publication p child out challenge)
    (state : VirtualState layout final returned)
    (mem : returned.mem = (afterSend layout out current).mem) :
    ReturnedQueue p child final challenge := by
  have same (a : Addr) (inside : (bufferLoan p child).Contains a) :
      (view p final).byteAt a = (view p out).byteAt a := by
    change final.mem[(p.physical a).toNat]?.getD 0 = out.mem[(p.physical a).toNat]?.getD 0
    rw [mapping, state.ram a (observe a inside), mem]
    exact projected_read (observe a inside)
  have apart (a : Addr) (inside : (bufferLoan p child).Contains a) :
      ¬privatePhysical p child (p.physical a) := by
    rintro ⟨q, privateSlot, eq⟩
    have ident := entry.platform.writeDistinct q a (.inl privateSlot) (.inr inside) eq
    exact (entry.stackApart q privateSlot).2.2 (ident.symm ▸ inside)
  have keep (a : Addr) (inside : (bufferLoan p child).Contains a)
      (eq : out.mem[(p.physical a).toNat]? = child.mem[(p.physical a).toNat]?) :
      (view p final).byteAt a = (view p child).byteAt a := by
    rw [same a inside]
    exact congrArg (fun v : Option (BitVec 8) => v.getD 0) eq
  dsimp only [publication] at result
  unfold ReturnedQueue
  by_cases enough : 120 ≤ available p child
  · rw [reference_fits _ _ _ enough] at result ⊢
    have fits : Fits p child := by
      rw [Fits, ← inputs.packetLength, action_size]
      exact enough
    exact ⟨publish_congr entry fits inputs.packetLength same result.1,
      fun a hit away => keep a hit (result.2 _ (apart a hit) away)⟩
  · rw [reference_short _ _ _ (Nat.lt_of_not_ge enough)] at result ⊢
    exact fun a hit => keep a hit (result _ (apart a hit))

end Discv5.SendWhoareyou.RISCV64
