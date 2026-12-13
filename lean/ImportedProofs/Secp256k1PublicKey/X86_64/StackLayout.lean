import ImportedProofs.Secp256k1PublicKey.X86_64.PrepareValues

set_option maxRecDepth 12000

namespace Discv5.Imported.Secp256k1PublicKey.X86_64

open X86
open Crypto.Baseline (Region Authority)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion_valid disjoint_subsets)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (CodeAuthority)

def fullStack (s : Cpu) : Region := ⟨s.regs.get .rsp - 1264#64, 1264⟩
def outputArea (s : Cpu) : Region := ⟨s.regs.get .rsi, 33⟩

structure StackResources (s : Cpu) (a : Authority) : Prop where
  available : 1264 ≤ (s.regs.get .rsp).toNat
  aligned : (s.regs.get .rsp).toNat % 16 = 8
  read : Readable a (fullStack s)
  write : Writable a (fullStack s)

theorem StackResources.valid {s : Cpu} {a : Authority} (r : StackResources s a) : (fullStack s).Valid :=
  stackRegion_valid _ _ r.available

theorem StackResources.inside {s : Cpu} {a : Authority} (r : StackResources s a) {off size : Nat}
    (fits : off + size ≤ 1264) :
    ∀ p, (regionSlice (fullStack s) off size).Contains p → (fullStack s).Contains p :=
  regionSlice_inside _ _ _ r.valid fits

theorem StackResources.readSlice {s : Cpu} {a : Authority} (r : StackResources s a) {off size : Nat}
    (fits : off + size ≤ 1264) : Readable a (regionSlice (fullStack s) off size) :=
  fun p h => r.read p (r.inside fits p h)

theorem StackResources.writeSlice {s : Cpu} {a : Authority} (r : StackResources s a) {off size : Nat}
    (fits : off + size ≤ 1264) : Writable a (regionSlice (fullStack s) off size) :=
  fun p h => r.write p (r.inside fits p h)

theorem local_slice (s : Cpu) : localArea s = regionSlice (fullStack s) 920 296 := by
  unfold localArea regionSlice fullStack
  apply congrArg (fun x => Region.mk x _)
  bv_omega

theorem saved_slice (s : Cpu) : savedArea s = regionSlice (fullStack s) 1216 48 := by
  unfold savedArea Crypto.HMACSHA256.X86_64.savedBase regionSlice fullStack
  apply congrArg (fun x => Region.mk x _)
  bv_omega

theorem scratch_slice {s u : Cpu} (same : u.regs.get .rsp = s.regs.get .rsp - 344#64) :
    childScratch u = regionSlice (fullStack s) 0 920 := by
  unfold childScratch regionSlice fullStack
  rw [same]
  apply congrArg (fun x => Region.mk x _)
  bv_omega

theorem outputs_slice {s u : Cpu} (same : u.regs.get .rsp = s.regs.get .rsp - 344#64) :
    childOutputs u = regionSlice (fullStack s) 1048 160 := by
  unfold childOutputs regionSlice fullStack
  rw [same]
  apply congrArg (fun x => Region.mk x _)
  bv_omega

theorem call_slot {s u : Cpu} {a : Authority} (r : StackResources s a)
    (same : u.regs.get .rsp = s.regs.get .rsp - 344#64) :
    ∀ p, DataByte ⟨true, u.regs.get .rsp - 8#64, 8⟩ p → canonical p = true ∧ a.writable p := by
  have link : u.regs.get .rsp - 8#64 = (regionSlice (fullStack s) 912 8).base := by
    simp only [same, regionSlice, fullStack]
    bv_omega
  rw [link]
  have valid : (regionSlice (fullStack s) 912 8).Valid :=
    regionSlice_valid _ _ _ r.valid (by decide : 912 + 8 ≤ 1264)
  simpa only [BitVec.add_zero] using
    (blockWrite valid (r.writeSlice (by decide : 912 + 8 ≤ 1264)) 0 (by change 8 ≤ 8; decide))

set_option maxHeartbeats 6000000 in
theorem kept_initial {s t : Cpu} {a : Authority} {p : Val} (r : StackResources s a)
    (prepared : PreparedInputs s t) (outside : ¬ (fullStack s).Contains p) :
    t.mem.read p = s.mem.read p := by
  have localAway : ¬ (localArea s).Contains p := by
    rw [local_slice]
    exact fun h => outside (r.inside (by decide : 920 + 296 ≤ 1264) p h)
  have savedAway : ¬ (savedArea s).Contains p := by
    rw [saved_slice]
    exact fun h => outside (r.inside (by decide : 1216 + 48 ≤ 1264) p h)
  refine (prepared.localFrame p localAway).trans ?_
  change (Crypto.HMACSHA256.X86_64.enteredFrame .finish s).mem.read p = s.mem.read p
  apply Crypto.HMACSHA256.X86_64.frame_saved_outside .finish
  have valid : (savedArea s).Valid := by
    rw [saved_slice]
    exact regionSlice_valid _ _ _ r.valid (by decide : 1216 + 48 ≤ 1264)
  exact caller_outside_delta _ valid p savedAway

end Discv5.Imported.Secp256k1PublicKey.X86_64
