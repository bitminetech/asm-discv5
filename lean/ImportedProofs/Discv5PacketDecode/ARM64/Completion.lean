import ImportedProofs.Discv5PacketDecode.ARM64.Replay

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Baseline (Region CallAccess)
open Discv5.SendWhoareyou.ARM64 (fetched_instruction)
open Discv5.MessageDecrypt.ARM64 (idle)
open EthLibPacket.Networking.Discv5 (NodeId)

set_option maxRecDepth 12000

theorem Entry.exit_outside {base copy ctr loadBE calls s packet nodeId}
    (entry : Entry base copy ctr loadBE calls s packet nodeId) (r : Routine) :
    (imageAt base copy ctr loadBE calls r).fetch (s.readReg64 .lr) = none := by
  let image := imageAt base copy ctr loadBE calls r
  have loaded : image.CodeLoaded s.mem := by
    cases r with
    | decode => exact entry.wrapperImage
    | copy => exact entry.copyImage
    | loadBE => exact entry.loadBEImage
    | ctr r => exact entry.ctrImage r
  cases found : image.fetch (s.readReg64 .lr) with
  | none => rfl
  | some op =>
    have span : (⟨image.base, image.code.length⟩ : Region).Valid := (codeLoaded_iff.mp loaded).2.1
    have whereAt : (⟨image.base, image.code.length⟩ : Region).Contains (s.readReg64 .lr) := by
      apply within_region span
      exact fetch_address_in_code found
    exact False.elim (entry.linkOutside (by
      cases r with
      | decode => exact .inl whereAt
      | copy => exact .inr (.inl whereAt)
      | loadBE => exact .inr (.inr (.inl whereAt))
      | ctr r => exact .inr (.inr (.inr ⟨r, whereAt⟩))))

theorem execution_unique {Image : Type} {image : Image → Program} {s t u : State}
    {first second : List InstructionObservation} {exit : Addr}
    (left : LinkedExecution image s first t) (right : LinkedExecution image s second u)
    (endLeft : t.pc = exit) (endRight : u.pc = exit) (outside : ∀ r, (image r).fetch exit = none) :
    t = u ∧ first = second := by
  induction left generalizing u second with
  | nil =>
    cases right with
    | nil => exact ⟨rfl, rfl⟩
    | @step _ _ _ r _ _ _ decoded _ _ =>
      rw [endLeft, outside r] at decoded
      contradiction
  | @step _ _ _ r _ _ _ decoded fetched _ ih =>
    cases right with
    | nil =>
      rw [endRight, outside r] at decoded
      contradiction
    | step _ _ _ fetched' tail =>
      cases fetched_instruction fetched fetched'
      obtain ⟨rfl, rfl⟩ := ih tail endLeft endRight
      exact ⟨rfl, rfl⟩

structure Completed (base copy ctr loadBE : Addr) (calls : CallWords) (s t : State)
    (events : List InstructionObservation) : Prop where
  native : LinkedExecution (imageAt base copy ctr loadBE calls) s events t
  returned : t.pc = s.readReg64 .lr

theorem Entry.completed {base copy ctr loadBE calls s packet nodeId}
    (entry : Entry base copy ctr loadBE calls s packet nodeId)
    (copyPlaced : (⟨copy, 48⟩ : Region).Disjoint (imageRegion base))
    (bePlaced : (⟨loadBE, 32⟩ : Region).Disjoint (imageRegion base)) :
    ∃ t events, Completed base copy ctr loadBE calls s t events ∧
      events.length ≤ decodeBudget packet ∧ CompletedResult s t (reference nodeId packet.bytes) ∧
      (∀ e ∈ events, CallAccess (scope base copy ctr loadBE s packet.size) (observedAccessEvent e)) ∧
      ∀ u other, Completed base copy ctr loadBE calls s u other → t = u ∧ events = other := by
  let loan := scope base copy ctr loadBE s packet.size
  obtain ⟨t, events, scheduled, len, result, grants, _, _⟩ := entry.scheduled copyPlaced bePlaced (idle loan) 0
  have native := Discv5.MessageDecrypt.ARM64.LinkedSchedule.idle_execution scheduled result.live
  refine ⟨t, events, ⟨native, result.returnPC⟩, len,
    ⟨result.returnPC, result.stack, result.live, result.result, result.calleeSaved, result.encoded, ?_⟩,
    grants, fun _ _ second => execution_unique native second.native result.returnPC second.returned entry.exit_outside⟩
  intro p noHeader noStack
  apply Discv5.MessageDecrypt.ARM64.LinkedExecution.keeps_other_cells native
  intro event member write
  rcases (grants event member).2.1 p write with header | stack
  · exact noHeader header
  · exact noStack stack

end Discv5.PacketDecode.ARM64
