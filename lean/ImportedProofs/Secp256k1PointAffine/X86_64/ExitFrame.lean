import ImportedProofs.Secp256k1PointAffine.X86_64.Coordinates

namespace Discv5.Imported.Secp256k1PointAffine.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion_slice frame_base_end)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority pushedMemory savedBase savedOffset frame_saved_word frame_saved_memory)
open Crypto.P256.ModPow.X86_64 (read_word_of_agreement write_one_outside)
open Crypto.X86_64 (savedReg)

def saveRegion (s : Cpu) : Region := regionSlice (callStack s) 256 48

theorem save_base (s : Cpu) : (saveRegion s).base = savedBase s := by
  rw [saveRegion, callStack, stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem WrapperEntry.stack_link_apart {s : Cpu} {a : Authority} (h : WrapperEntry s a) :
    (callStack s).Disjoint (callReturn s) := by
  intro p both
  obtain ⟨stack, link⟩ := both
  have endEq := frame_base_end (s.regs.get .rsp) 304 h.stackSize
  change (s.regs.get .rsp - 304#64).toNat ≤ p.toNat ∧ p.toNat < (s.regs.get .rsp - 304#64).toNat + 304 at stack
  change (s.regs.get .rsp).toNat ≤ p.toNat ∧ p.toNat < (s.regs.get .rsp).toNat + 8 at link
  omega

theorem SequenceState.original_link {s t : Cpu} {a : Authority} (stage : SequenceState s t a)
    (h : WrapperEntry s a) (permissions : ScopedAuthority (scope s) a) :
    t.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
  have same (p : Val) (slot : (callReturn s).Contains p) : t.mem.read p = s.mem.read p := by
    apply stage.replay.keeps_unwritable
    intro write
    exact (permissions.write p write).elim
      (fun stack => h.stack_link_apart p ⟨stack, slot⟩) (fun output => h.linkOutput p ⟨slot, output⟩)
  have word := read_word_of_agreement s.mem t.mem (callReturn s) h.link.extent same 0 (by change 8 ≤ 8; decide)
  simpa [callReturn] using word

attribute [local irreducible] powerEntry entryState afterPower ProductSite.out

theorem WrapperEntry.power_preserves_saved {s : Cpu} {a : Authority} (h : WrapperEntry s a)
    (permissions : ScopedAuthority (scope s) a) (p : Val) (saved : (saveRegion s).Contains p) :
    (afterPower h permissions).mem.read p = (pushedMemory s 6).read p := by
  let c := (h.power_admission permissions).invocation
  have entered := power_entry_effect s h.live h.power_target
  have saveAway (off width : Nat) (earlier : off + width ≤ 256) :
      ¬(regionSlice (callStack s) off width).Contains p :=
    fun hit => regionSlices_disjoint _ off width 256 48 h.stackRead.extent earlier
      (by change 304 ≤ 304; decide) p ⟨hit, saved⟩
  have frameAway : ¬(Crypto.P256.ModPow.X86_64.stack (powerEntry s)).Contains p := by
    rw [power_stack_slice entered]
    exact saveAway 0 176 (by decide)
  have resultAway : ¬(Crypto.P256.ModPow.X86_64.destination (powerEntry s)).Contains p := by
    rw [power_result_slice entered]
    exact saveAway 184 32 (by decide)
  have frame := c.final_frame p frameAway resultAway
  have linkValid := regionSlice_valid _ 176 8 h.stackRead.extent (by change 184 ≤ 304; decide)
  have call := write_one_outside (entryState s).mem _ linkValid (by change 8 ≤ 8; decide)
    (s.rip + 0x55#64) p (saveAway 176 8 (by decide))
  have addr : (regionSlice (callStack s) 176 8).base = s.regs.get .rsp - 128#64 := by
    rw [← power_link_slice entered]
    exact entered.stack
  rw [addr] at call
  rw [show c.cpu = powerEntry s from rfl, entered.memory] at frame
  unfold afterPower
  exact frame.trans (call.trans (h.entry_keeps_outside_one p (saveAway 216 32 (by decide))))

private theorem product_preserves_saved {s t : Cpu} {a : Authority} (h : WrapperEntry s a)
    {site : ProductSite} (run : ProductRun s t a site) (p : Val) (saved : (saveRegion s).Contains p) :
    (site.out t).mem.read p = t.mem.read p := by
  apply run.frame
  · intro scratch
    exact regionSlices_disjoint _ 128 56 256 48 h.stackRead.extent (by decide)
      (by change 304 ≤ 304; decide) p ⟨scratch, saved⟩
  · intro output
    exact h.stackOutput p ⟨regionSlice_inside _ 256 48 h.stackRead.extent
      (by change 304 ≤ 304; decide) p saved, site.output_inside h p output⟩

theorem ProductSequence.saved_word {s : Cpu} {a : Authority} {h : WrapperEntry s a}
    {permissions : ScopedAuthority (scope s) a} {t : Cpu} (sequence : ProductSequence h permissions t)
    (i : Fin 6) :
    (afterYDecode t).mem.readSize .q ((saveRegion s).base + BitVec.ofNat 64 (savedOffset i)) =
      s.regs.get (savedReg i) := by
  have savedValid : (saveRegion s).Valid :=
    regionSlice_valid _ 256 48 h.stackRead.extent (by change 304 ≤ 304; decide)
  have same (p : Val) (saved : (saveRegion s).Contains p) :
      (afterYDecode t).mem.read p = (pushedMemory s 6).read p := by
    have xp := product_preserves_saved h sequence.xProduct p saved
    have xd := product_preserves_saved h sequence.xDecode p saved
    have yp := product_preserves_saved h sequence.yProduct p saved
    have yd := product_preserves_saved h sequence.yDecode p saved
    have initial := h.power_preserves_saved permissions p saved
    rw [← sequence.start] at initial
    exact yd.trans (yp.trans (xd.trans (xp.trans initial)))
  have fit : savedOffset i + 8 ≤ (saveRegion s).bytes := by
    have index := i.isLt
    change 8 * (5 - i.val) + 8 ≤ 48
    omega
  rw [read_word_of_agreement _ _ _ savedValid same (savedOffset i) fit, save_base, ← frame_saved_memory .entry]
  exact frame_saved_word .entry s i

end Discv5.Imported.Secp256k1PointAffine.X86_64
