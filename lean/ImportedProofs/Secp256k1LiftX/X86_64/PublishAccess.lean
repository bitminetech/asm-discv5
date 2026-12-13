import ImportedProofs.Secp256k1LiftX.X86_64.FinishAccess

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid stackRegion_slice)
open Crypto.P256.ModPow.X86_64 (CopyAccess checked_access copy_control copy_grants)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_append)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (Readable.slice)

theorem Invocation.publish_data {s t : Cpu} {a : Authority} (h : Invocation s a)
    (ctx : BodyContext s t) : DataGrants a publish t := by
  let locals := regionSlice (stackReserve s) 184 200
  have localRead := Readable.slice h.stackRead 184 200 (by change 384 ≤ 432; decide)
  have base : locals.base = t.regs.get .rsp := by
    change (regionSlice (stackReserve s) 184 200).base = _
    rw [stackReserve, stackRegion_slice _ _ _ _ (by decide), ctx.stack]
  have yAccess : CopyAccess (a := a) t .rsp .rbx 64 32 4 := by
    constructor
    · intro i fit
      rw [← base]
      exact checked_access false localRead.extent localRead.read _ 8 (by change 64 + 8*i+8 ≤ 200; omega)
    · intro i fit
      rw [ctx.output]
      exact checked_access (r := outputRegion s) true h.outputWrite.extent h.outputWrite.write _ 8
        (by change 32 + 8*i+8 ≤ 96; omega)
  let u := execute publishY t
  have uCtx := copy_control t .rsp .rbx 64 32 (fun _ => 5) (fun _ => 4) 4 ctx.live (by decide)
  have zAccess : CopyAccess (a := a) u .r15 .rbx 40 64 4 := by
    constructor
    · intro i fit
      rw [show u.regs.get .r15 = _ from uCtx.regs .r15 (by decide), ctx.table]
      exact checked_access false h.constants.extent h.constants.read _ 8
        (by change 40 + 8*i+8 ≤ 104; omega)
    · intro i fit
      rw [show u.regs.get .rbx = _ from uCtx.regs .rbx (by decide), ctx.output]
      exact checked_access (r := outputRegion s) true h.outputWrite.extent h.outputWrite.write _ 8
        (by change 64 + 8*i+8 ≤ 96; omega)
  unfold publish
  rw [data_grants_append, data_grants_append]
  exact ⟨⟨copy_grants _ _ _ _ _ _ _ _ ctx.live (by decide) (by decide) yAccess,
    copy_grants _ _ _ _ _ _ _ _ uCtx.live (by decide) (by decide) zAccess⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩

private theorem outside_output {s : Cpu} {a : Authority} (h : Invocation s a) (offset : Nat)
    (fit : offset + 32 ≤ 96) (p : Val) (away : ¬(outputRegion s).Contains p) :
    32 ≤ (p - (s.regs.get .rdi + BitVec.ofNat 64 offset)).toNat := by
  let r := regionSlice (outputRegion s) offset 32
  have extent := regionSlice_valid (outputRegion s) offset 32 h.outputRead.extent fit
  have outside : ¬r.Contains p := fun hit => away (regionSlice_inside (outputRegion s) offset 32 h.outputRead.extent fit p hit)
  exact caller_outside_delta r extent p outside

theorem Invocation.publish_separation {s t : Cpu} {a : Authority} (h : Invocation s a)
    (ctx : BodyContext s t) : PublishSeparation t := by
  have y (i : Nat) (fit : i < 4) (j : Fin 8) :
      (stackReserve s).Contains (t.regs.get .rsp + BitVec.ofNat 64 (64 + 8*i) + BitVec.ofNat 64 j.val) := by
    have base : (regionSlice (stackReserve s) 184 200).base = t.regs.get .rsp := by
      rw [stackReserve, stackRegion_slice _ _ _ _ (by decide), ctx.stack]
    have loc := Readable.slice h.stackRead 184 200 (by change 384 ≤ 432; decide)
    have hit := caller_region_contains_offset (regionSlice (stackReserve s) 184 200) loc.extent
      (64+8*i+j.val) (by change _ < 200; omega)
    rw [base, BitVec.ofNat_add, ← BitVec.add_assoc] at hit
    exact regionSlice_inside (stackReserve s) 184 200 h.stackRead.extent (by change 384 ≤ 432; decide) _ hit
  have z (i : Nat) (fit : i < 4) (j : Fin 8) :
      (linkedImage s).Contains (t.regs.get .r15 + BitVec.ofNat 64 (40 + 8*i) + BitVec.ofNat 64 j.val) := by
    have hit := caller_region_contains_offset (constantsRegion s) h.constants.extent
      (40+8*i+j.val) (by change _ < 104; omega)
    rw [← ctx.table, BitVec.ofNat_add, ← BitVec.add_assoc] at hit
    exact regionSlice_inside (linkedImage s) 0x1358 104 h.image (by change _ ≤ 0x14e8; decide) _ hit
  constructor
  · intro i fit j
    rw [ctx.output]
    exact outside_output h 32 (by decide) _ (fun hit => h.stackOutput _ ⟨y i fit j, hit⟩)
  · intro i fit j
    rw [ctx.output]
    exact outside_output h 32 (by decide) _ (fun hit => h.outputCode _ ⟨hit, z i fit j⟩)
  · intro i fit j
    rw [ctx.output]
    exact outside_output h 64 (by decide) _ (fun hit => h.outputCode _ ⟨hit, z i fit j⟩)

end Discv5.Imported.Secp256k1LiftX.X86_64
