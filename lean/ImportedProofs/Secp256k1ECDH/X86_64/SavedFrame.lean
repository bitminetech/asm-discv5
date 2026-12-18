import ImportedProofs.Secp256k1ECDH.X86_64.LiftReturn
import ImportedProofs.Secp256k1ECDH.X86_64.Exit

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.HMACSHA256 (regionSlice stackRegion_slice regionSlice_inside regionSlices_disjoint frame_base_end)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset pushedMemory store64_outside returnSlots
  popInstruction releaseFrame release_step)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.Kzg.FrMul.X86_64 (restore_grants)
open Crypto.P256.ModPow.X86_64 (Readable checked_access read_word_of_agreement)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.X86_64 (savedReg)
open Secp256k1LiftX.X86_64 (returnPC pushed_outside saved_value stackReserve outputRegion)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (Readable.slice)

def saveRegion (s : Cpu) : Region := regionSlice (stack s) 1216 48

theorem save_base (s : Cpu) : (saveRegion s).base = savedBase s := by
  unfold saveRegion stack
  rw [stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem Entry.stack_link {s : Cpu} {a : Authority} (h : Entry s a) : (stack s).Disjoint (link s) := by
  intro p hit
  have scratch := hit.1.2
  have stored := hit.2.1
  change (s.regs.get .rsp - BitVec.ofNat 64 1264).toNat + 1264 > p.toNat at scratch
  change (s.regs.get .rsp).toNat ≤ p.toNat at stored
  rw [frame_base_end _ _ h.room] at scratch
  omega

private theorem Entry.saved_read {s : Cpu} {a : Authority} (h : Entry s a) : Readable (saveRegion s) a :=
  Readable.slice h.stackRead 1216 48 (by decide : 1216 + 48 ≤ 1264)

private theorem Entry.call_store_outside {s : Cpu} {a : Authority} (h : Entry s a) (p : Val)
    (outside : ¬ (regionSlice (stack s) 912 8).Contains p) :
    (liftState s).mem.read p = (pushedMemory s 6).read p := by
  let slot := regionSlice (stack s) 912 8
  have read := Readable.slice h.stackRead 912 8 (by decide : 912 + 8 ≤ 1264)
  have separation := caller_outside_delta slot read.extent p outside
  have addr : slot.base = s.regs.get .rsp - 352#64 := by
    change (regionSlice (stack s) 912 8).base = _
    rw [stack, stackRegion_slice _ _ _ _ (by decide)]
  rw [addr] at separation
  rw [h.lift_args.memory]
  exact store64_outside _ _ _ _ separation

theorem Entry.lift_mem_outside {s : Cpu} {a : Authority} (h : Entry s a) (p : Val)
    (outside : ¬ (stack s).Contains p) : (liftState s).mem.read p = s.mem.read p := by
  have former := h.call_store_outside p (fun hit => outside (regionSlice_inside _ _ _ h.stackRead.extent (by change _ ≤ 1264; decide) p hit))
  have distance := caller_outside_delta (saveRegion s) h.saved_read.extent p
    (fun hit => outside (regionSlice_inside _ 1216 48 h.stackRead.extent (by change _ ≤ 1264; decide) p hit))
  rw [save_base] at distance
  exact former.trans (pushed_outside _ _ distance)

theorem Entry.lift_return_outside {s t : Cpu} {a : Authority} (h : Entry s a) (ret : PeerReady s t)
    (p : Val) (outside : ¬ (stack s).Contains p) : t.mem.read p = s.mem.read p := by
  refine (ret.frame p ?_ ?_).trans (h.lift_mem_outside p outside)
  · rw [h.lift_stack]
    exact fun hit => outside (regionSlice_inside _ _ _ h.stackRead.extent (by change _ ≤ 1264; decide) p hit)
  · rw [h.lift_output]
    exact fun hit => outside (regionSlice_inside _ _ _ h.stackRead.extent (by change _ ≤ 1264; decide) p hit)

theorem Entry.lift_return_link {s t : Cpu} {a : Authority} (h : Entry s a) (ret : PeerReady s t) :
    t.mem.readSize .q (s.regs.get .rsp) = returnPC s := by
  have reading := read_word_of_agreement s.mem t.mem (link s) h.linkRead.extent
    (fun p hit => h.lift_return_outside ret p (fun stack => h.stack_link p ⟨stack, hit⟩)) 0 (by change 0 + 8 ≤ 8; decide)
  simpa only [link, returnPC, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using reading

theorem Entry.lift_return_saved {s t : Cpu} {a : Authority} (h : Entry s a) (ret : PeerReady s t)
    (i : Fin 6) :
    t.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) = s.regs.get (savedReg i) := by
  have words : ∀ p, (saveRegion s).Contains p → t.mem.read p = (pushedMemory s 6).read p := by
    intro p hit
    have outsideStack : ¬ (stackReserve (liftState s)).Contains p := by
      rw [h.lift_stack]
      exact fun inside => regionSlices_disjoint _ 480 432 1216 48 h.stackRead.extent (by decide) (by change _ ≤ 1264; decide) p ⟨inside, hit⟩
    have outsidePoint : ¬ (outputRegion (liftState s)).Contains p := by
      rw [h.lift_output]
      exact fun inside => regionSlices_disjoint _ 920 96 1216 48 h.stackRead.extent (by decide) (by change _ ≤ 1264; decide) p ⟨inside, hit⟩
    have outsideSlot : ¬ (regionSlice (stack s) 912 8).Contains p :=
      fun inside => regionSlices_disjoint _ 912 8 1216 48 h.stackRead.extent (by decide) (by change _ ≤ 1264; decide) p ⟨inside, hit⟩
    exact (ret.frame p outsideStack outsidePoint).trans (h.call_store_outside p outsideSlot)
  have width : savedOffset i + 8 ≤ 48 := by
    unfold savedOffset
    have := i.isLt
    omega
  have equality := read_word_of_agreement _ _ (saveRegion s) h.saved_read.extent words (savedOffset i) width
  rw [save_base] at equality
  exact equality.trans (saved_value _ _)

private theorem pop_data {a : Authority} (slots : List (GPR × Nat)) (s : Cpu)
    (grants : Crypto.Kzg.FrMul.X86_64.DataGrants a (slots.map popInstruction ++ [returnInstr]) s) :
    DataGrants a (slots.map popInstruction ++ [returnInstr]) s := by
  induction slots generalizing s with
  | nil => exact grants
  | cons item rest ih => exact ⟨grants.1, ih _ grants.2⟩

theorem Entry.leave_data {s t : Cpu} {a : Authority} (h : Entry s a)
    (sp : t.regs.get .rsp = s.regs.get .rsp - 344#64) (live : t.ms = none) :
    DataGrants a leave t := by
  change DataGrants a (⟨.bin .add .q (.reg .rsp) (.imm 296#64), 7⟩ ::
    (returnSlots.map popInstruction ++ [returnInstr])) t
  refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  rw [release_step _ _ _ live]
  have safe : ∀ r ∈ returnSlots, r.1 ≠ GPR.rsp := by decide +kernel
  apply pop_data
  refine restore_grants returnSlots (saveRegion s).base 0 (releaseFrame t 296 7) live ?_ safe (by decide) ?_
  · change (t.regs.set .rsp (t.regs.get .rsp + 296#64)).get .rsp = (saveRegion s).base + BitVec.ofNat 64 0
    rw [Regs.get_set_same, sp, save_base, savedBase]
    bv_omega
  · intro j _ aligned extent
    change j + 8 ≤ 56 at extent
    by_cases fits : j + 8 ≤ 48
    · exact checked_access false h.saved_read.extent h.saved_read.read _ _ fits
    · have onlyLink : j = 48 := by omega
      have address : (saveRegion s).base + BitVec.ofNat 64 j = (link s).base := by
        rw [onlyLink, save_base, savedBase, BitVec.sub_add_cancel]
        rfl
      rw [address]
      have rights := checked_access false h.linkRead.extent h.linkRead.read 0 8 (by change 0 + 8 ≤ 8; decide)
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using rights

theorem ValidationTrace.peerFrame {s t : Cpu} {a : Authority} {events} (trace : ValidationTrace s a t events) :
    ∃ u, PeerReady s u ∧ t.mem = u.mem := by
  cases trace with
  | invalidPeer _ ready => exact ⟨_, ready, rfl⟩
  | scalar _ ready _ _ memory => exact ⟨_, ready, memory⟩

end Discv5.Imported.Secp256k1ECDH.X86_64
