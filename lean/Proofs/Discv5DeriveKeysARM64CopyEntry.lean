import Proofs.Discv5DeriveKeysARM64CopyImage

namespace Discv5.DeriveKeys.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write)
open Crypto.AES128GCMAE.ARM64 (Readable)
open Discv5.Copy.ARM64 (Entry Within continuation destination source size)

set_option maxRecDepth 12000

variable {s u : State} {layout : LinkLayout} {piece : Piece}

theorem ofWithin (r : Region) (valid : r.Valid) {p : Address}
    (hit : Within r.base r.bytes p) : r.Contains p := by
  obtain ⟨j, inside, rfl⟩ := hit
  exact caller_region_contains_offset _ valid j inside

theorem CopyImage.sourceGrant (image : CopyImage s) (g : Grants layout s) (copy : Piece) :
    Readable s.mem (copy.src (buffers s) (protocol s)) := by
  cases copy with
  | salt => exact g.challenge
  | label => exact image.read
  | ids => exact g.ids

theorem CopySite.entry (e : CopySite piece s u) (h : Layout s) (g : Grants layout s)
    (image : CopyImage s) : Entry u := by
  have src := image.sourceGrant g piece
  have dest := h.target piece
  have read := caller_region_read _ _ src.valid src.bytes 0 piece.size (by rw [Nat.zero_add]; exact Nat.le_refl _)
  have write := caller_region_write s.mem _ dest
    (fun p inside => g.stackWrite.writes p (h.copyInside piece p inside)) 0 piece.size
    (by rw [Nat.zero_add]; exact Nat.le_refl _)
  have link : continuation u = resumePC piece s := e.link
  have count : size u = piece.size := e.count
  have inside {p : Address} (hit : Within (u.readReg64 .x0) (size u) p) :
      (Discv5.DeriveKeys.ARM64.stack s).Contains p := by
    rw [e.dst, count] at hit
    exact h.copyInside piece p (ofWithin _ dest hit)
  refine ⟨⟨⟨e.loaded image, e.live, ?_⟩, rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e.pc, link]
    exact fun hit => return_outside s piece (ofWithin _ image.valid hit)
  · rw [e.dst, count, e.forward.write]
    simpa only [Piece.dst, BitVec.add_zero] using write
  · rw [e.src, count]
    apply e.forward.read
    simpa only [Piece.src, BitVec.add_zero] using read
  · intro p code hit
    rw [e.pc] at code
    exact image.separate p ⟨inside hit, ofWithin _ image.valid code⟩
  · intro p input hit
    rw [e.src, count] at input
    exact piece.separate h.buffersValid image.label.separate p ⟨inside hit, ofWithin _ src.valid input⟩
  · rw [e.pc]; exact image.valid
  · rw [source, e.src, count]; exact src.valid
  · rw [destination, e.dst, count]; exact dest
  · rw [e.stack]; exact h.copyAlignment
  · rw [link]; exact image.aligned piece
  · rw [link, e.forward.executable]; exact image.executable piece

end Discv5.DeriveKeys.ARM64
