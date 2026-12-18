import Proofs.Discv5DeriveKeysX86_64CopyImage

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.Baseline (Region Authority)
open Crypto.P256.ModPow.X86_64 (Readable)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Discv5.Copy.X86_64 (Entry continuation)

set_option maxRecDepth 12000

variable {s u : Cpu} {a : Authority} {layout : LinkLayout} {piece : Piece}

def copyGrants (a : Authority) : Discv5.Copy.X86_64.Grants :=
  ⟨a.executable, a.readable, a.writable⟩

theorem CopyImage.sourceGrant (image : CopyImage s a) (g : Grants layout s a) (copy : Piece) :
    Readable (copy.src (buffers s) (protocol s)) a := by
  cases copy with
  | salt => exact g.challenge
  | label => exact image.read
  | ids => exact g.ids

def returnSlot (s : Cpu) : Region := ⟨frameSP s - 8#64, 8⟩

theorem slot_eq (s : Cpu) : returnSlot s = regionSlice (stack s) 1264 8 := by
  unfold returnSlot regionSlice stack
  congr 1
  bv_omega

theorem Layout.slotApart (h : Layout s) (copy : Piece) :
    (returnSlot s).Disjoint (copy.dst (workspace s)) := by
  rw [slot_eq, Piece.dst, Layout.workSlice]
  exact regionSlices_disjoint _ _ _ _ _ h.valid (by omega)
    (by change 1272 + copy.offset + copy.size ≤ 2088; have := copy.fits; omega)

theorem CopySite.entry (e : CopySite piece s u) (h : Layout s) (g : Grants layout s a)
    (image : CopyImage s a) : Entry (copyGrants a) u := by
  have src := image.sourceGrant g piece
  have link : continuation u = resumePC piece s := e.link
  have dest := h.target piece
  have fit : 1264 + 8 ≤ (Discv5.DeriveKeys.X86_64.stack s).bytes := by change 1264 + 8 ≤ 2088; decide
  have slot : (returnSlot s).Valid := by rw [slot_eq]; exact regionSlice_valid _ _ _ h.valid fit
  have slotIn (p : Address) (hit : (returnSlot s).Contains p) :
      (Discv5.DeriveKeys.X86_64.stack s).Contains p := by
    rw [slot_eq] at hit
    exact regionSlice_inside _ _ _ h.valid fit p hit
  have pc : u.rip = copyBase s := e.pc
  have dst : u.regs.rdi = workspace s + BitVec.ofNat 64 piece.offset := e.dst
  have input : u.regs.rsi = piece.input (buffers s) (protocol s) := e.src
  have len : u.regs.rdx.toNat = piece.size := e.count
  have sp : u.regs.rsp = frameSP s - 8#64 := e.stack
  refine ⟨e.loaded image, e.live, e.direction, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [Discv5.Copy.X86_64.code, Discv5.Copy.X86_64.source,
    Discv5.Copy.X86_64.destination, Discv5.Copy.X86_64.stack, link, pc, dst, input, len, sp]
  · exact image.valid
  · exact src.extent
  · exact dest
  · exact slot
  · exact fun p j k => piece.separate h.buffersValid image.label.separate p ⟨h.copyInside piece p k, j⟩
  · exact fun p j k => image.separate p ⟨h.copyInside piece p k, j⟩
  · exact fun p j k => h.slotApart piece p ⟨j, k⟩
  · exact h.copyAlignment
  · exact (image.resume piece).1
  · exact return_outside s piece
  · exact (image.resume piece).2
  · exact image.executable
  · exact fun p hit => (src.read p hit).2
  · exact fun p hit => (g.stackRead.read p (slotIn p hit)).2
  · exact fun p hit => (g.stackWrite.write p (h.copyInside piece p hit)).2

end Discv5.DeriveKeys.X86_64
