import ImportedProofs.Secp256k1LiftX.X86_64.Parse
import ImportedProofs.Secp256k1LiftX.X86_64.ExitAccess

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion_slice)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.PointLoad.X86_64 (modulusWordsAt)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (restrictAuthority)

private theorem Invocation.input_separate {s : Cpu} {a : Authority} (h : Invocation s a) :
    48 ≤ (s.regs.get .rsi - savedBase s).toNat := by
  let saved := regionSlice (stackReserve s) 384 48
  have extent := regionSlice_valid (stackReserve s) 384 48 h.stackRead.extent (by change 432 ≤ 432; decide)
  have ptr : saved.base = savedBase s := by
    change (regionSlice (stackReserve s) 384 48).base = _
    rw [stackReserve, stackRegion_slice _ _ _ _ (by decide)]
    rfl
  have input : (inputRegion s).Contains (s.regs.get .rsi) := by
    simpa only [inputRegion, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      caller_region_contains_offset (inputRegion s) h.input.extent 0 (by change 0 < 33; decide)
  have outside : ¬saved.Contains (s.regs.get .rsi) := by
    intro hit
    exact h.stackInput _ ⟨regionSlice_inside (stackReserve s) 384 48 h.stackRead.extent
      (by change 432 ≤ 432; decide) _ hit, input⟩
  have distance := caller_outside_delta saved extent _ outside
  rwa [ptr] at distance

private theorem Invocation.entry_code {s : Cpu} {a : Authority} (h : Invocation s a) :
    EntryCode s a := by
  have loaded := h.code .lift
  have executable := h.executable .lift
  have address : Routine.address s.rip .lift = s.rip := BitVec.add_zero _
  rw [address] at loaded executable
  exact ⟨loaded, ⟨executable.code, executable.separate⟩⟩

theorem Invocation.bad_tag {s : Cpu} {a : Authority} (h : Invocation s a)
    (invalid : ¬ recognizedTag (tagByte s)) :
    LinkedReplay (family s.rip) (restrictAuthority (scope s) a) s (malformedTrace s) (execute leaveCode (tagged s)) ∧
      Rejected s (execute leaveCode (tagged s)) := by
  let restricted := h.restrict
  obtain ⟨_, _, ctx, _⟩ := h.run_tag
  exact malformed_tag_replay restricted.entry_code h.live h.returns
    (h.near 0x234 (by change _ < 0x14e8; decide)) restricted.enter_data
    (restricted.tag_data (enter_effect s h.live).context) (restricted.leave_data ctx) h.input_separate invalid

theorem Invocation.bad_coordinate {s : Cpu} {a : Authority} (h : Invocation s a)
    (tag : recognizedTag (tagByte s)) (outside : prime ≤ (coordinate s).value) :
    LinkedReplay (family s.rip) (restrictAuthority (scope s) a) s (rangeTrace s) (execute leaveCode (checked s)) ∧
      Rejected s (execute leaveCode (checked s)) := by
  let restricted := h.restrict
  obtain ⟨_, _, taggedCtx, path⟩ := h.run_tag
  obtain ⟨_, _, _, ctx, _⟩ := h.run_coordinate tag
  have compared : (modulusWordsAt (tagged s)).value = prime := by
    change (readLimbs (tagged s).mem ((tagged s).regs.get .r15)).value = prime
    rw [taggedCtx.table]
    change (readLimbs (tagged s).mem (s.rip + 0x1358#64)).value = prime
    rw [h.image_limbs path (off := 0x1358) (by decide)]
    exact h.modulus
  have outsideNow : (modulusWordsAt (tagged s)).value ≤
      (Crypto.Kzg.FrFromDigest.digestWords (Crypto.X86_64.byteView (tagged s).mem)
        ((tagged s).regs.get .rbp + 1#64)).value := by
    rwa [compared, h.coordinate_same path taggedCtx]
  exact out_of_range_replay restricted.entry_code h.live h.returns
    (h.near 0x234 (by change _ < 0x14e8; decide)) restricted.enter_data
    (restricted.tag_data (enter_effect s h.live).context) (restricted.coordinate_data taggedCtx)
    (restricted.leave_data ctx) h.input_separate tag outsideNow

end Discv5.Imported.Secp256k1LiftX.X86_64
