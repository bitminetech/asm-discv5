import ImportedProofs.Discv5OnHandshake.Unchanged

namespace Discv5.OnHandshake

open Arm64 (Memory)
open Crypto.Baseline (Region)
open SendMessage (Layout Within offsets_apart offset_within disjoint_flip workPrefix)
open SendMessage.Layout (atOffset session_inside)
open PacketEncode (SameBytes)
open OnMessagePacket (Intact ScanFrame OpenKeep)
open AES128GHASH.RV64 (octets)

set_option maxHeartbeats 1200000

variable {l : Layout} {d : SendMessage.Input} {m n t : Memory} {i : Input}
  {j off : Nat} {src : Source} {code : Word}

/-- All writes between peer resolution and decryption are above the
    inbound datagram. The ENR publication is retained for NodeAdd. -/
structure ResolvedFrame (l : Layout) (m n : Memory) : Prop extends BeforeOpen l m n where
  record : SameBytes m n (publication l)

theorem ResolvedFrame.trans (a : ResolvedFrame l m n) (b : ResolvedFrame l n t) :
    ResolvedFrame l m t := ⟨a.toBeforeOpen.trans b.toBeforeOpen,a.record.trans b.record⟩

theorem ResolvedFrame.intact (v : l.Valid d) (step : Intact l m n) : ResolvedFrame l m n :=
  ⟨intact_before v step,(step.scratch v).inside (record_areas v 0 (by decide)).output⟩

theorem ResolvedFrame.tail {pos size : Nat} (v : l.Valid d)
    (low : 9384 ≤ pos) (high : pos + size ≤ l.scratch.bytes) (nonempty : 0 < size)
    (step : Retain l (atOffset l.scratch pos size) m n) : ResolvedFrame l m n := by
  have window := offset_within v.scratch.1 high nonempty
  have stable {b len : Nat} (fit : b + len ≤ 9384) (nz : 0 < len) :
      SameBytes m n (atOffset l.scratch b len) := by
    have sub := offset_within v.scratch.1 (off := b) (n := len) (by omega) nz
    have sep := offsets_apart v.scratch.1 (Nat.le_trans fit low) high nz nonempty
    exact ⟨sub.1,fun a x => step a (.inl (sub.2 _ x)) (fun y => sep a ⟨x,y⟩)⟩
  exact ⟨⟨⟨⟨v.state.1,fun a x => step a (.inr (.inr x))
    (fun y => v.stateScratch _ ⟨x,window.2 _ y⟩)⟩,
    ⟨v.actions.1,fun a x => step a (.inr (.inl x))
      (fun y => v.scratchActions _ ⟨window.2 _ y,x⟩)⟩,
    stable (b := 0) (len := 1200) (by decide) (by decide)⟩,
    stable (b := 8080) (len := 1304) (by decide) (by decide),
    stable (b := 5472) (len := 1304) (by decide) (by decide)⟩,
    stable (b := 2264) (len := 3208) (by decide) (by decide)⟩

theorem VerifyResult.preserved (v : l.Valid d) (step : VerifyResult l i j src m n code) :
    ResolvedFrame l m n :=
  ResolvedFrame.tail (pos := 11016) (size := 8) v (by decide) (by have := v.room; omega)
    (by decide) step.unchanged

theorem Moved.preserved {side : Party} (v : l.Valid d) (step : Moved l side m n) :
    ResolvedFrame l m n := by
  have room := v.room
  cases side with
  | initiator =>
    exact ResolvedFrame.tail (pos := 11024) (size := 32) v (by decide)
      (by omega) (by decide) step.rest
  | recipient =>
    exact ResolvedFrame.tail (pos := 11056) (size := 32) v (by decide)
      (by omega) (by decide) step.rest

theorem KeyResult.preserved (v : l.Valid d) (step : KeyResult l i j m n code) :
    ResolvedFrame l m n :=
  ResolvedFrame.tail (pos := 13064) (size := 32) v (by decide) (by have := v.room; omega)
    (by decide) step.rest

theorem RecordFrame.preserved (v : l.Valid d) (step : RecordFrame l m n) :
    BeforeOpen l m n := by
  have room := v.room
  have loan := record_areas v 0 (by decide)
  have stable {b len : Nat} (fit : b + len ≤ 9384) (nz : 0 < len)
      (side : b + len ≤ 2264 ∨ 5472 ≤ b) :
      SameBytes m n (atOffset l.scratch b len) := by
    have sub := offset_within v.scratch.1 (off := b) (n := len) (by omega) nz
    have sep : (atOffset l.scratch b len).Disjoint (arena l) :=
      offsets_apart v.scratch.1 (by omega) (by omega) nz (by decide)
    have out : (atOffset l.scratch b len).Disjoint (publication l) := by
      rcases side with before|after
      · exact offsets_apart v.scratch.1 before (by omega) nz (by decide)
      · exact disjoint_flip (offsets_apart v.scratch.1 after (by omega) (by decide) nz)
    exact ⟨sub.1,fun a x => step a (.inl (.inl (sub.2 _ x)))
      (fun y => sep a ⟨x,y⟩) (fun y => out a ⟨x,y⟩)⟩
  exact ⟨⟨⟨v.state.1,fun a x => step a (.inl (.inr (.inr x)))
    (fun y => v.stateScratch _ ⟨x,loan.scratch.2 _ y⟩)
    (fun y => v.stateScratch _ ⟨x,loan.output.2 _ y⟩)⟩,
    ⟨v.actions.1,fun a x => step a (.inl (.inr (.inl x)))
      (fun y => v.scratchActions _ ⟨loan.scratch.2 _ y,x⟩)
      (fun y => v.scratchActions _ ⟨loan.output.2 _ y,x⟩)⟩,
    stable (b := 0) (len := 1200) (by decide) (by decide) (by decide)⟩,
    stable (b := 8080) (len := 1304) (by decide) (by decide) (by decide),
    stable (b := 5472) (len := 1304) (by decide) (by decide) (by decide)⟩

end Discv5.OnHandshake
