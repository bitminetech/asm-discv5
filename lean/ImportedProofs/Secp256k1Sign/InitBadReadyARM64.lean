import ImportedProofs.Secp256k1Sign.InitBadAccessARM64

namespace Discv5.Init.ARM64.Example

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Crypto.Secp256k1.PublicKey.ARM64 (Image imagesAt)
open RecordBuild.Change (window)

set_option maxRecDepth 56000
set_option maxHeartbeats 4200000

open Crypto.Secp256k1.PublicKey.ARM64 (input output constants borrowScope)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)
open Discv5.Imported.Secp256k1PointMul.ARM64
  (view_mem view_reg restrict_byte_read restrict_byte_write)
open Crypto.Baseline (Region)

variable {s : State}

local notation "workArea" => Crypto.Secp256k1.PublicKey.ARM64.frame

theorem Mounted.ready (m : Mounted s) : KeyCall.Ready keyBase s := by
  obtain ⟨orderWord,values⟩ := constant_data (s := KeyCall.child keyBase s) m.constant
  have a : input (KeyCall.child keyBase s) = input s := by
    rw [input,KeyCall.child,view_reg]; rfl
  have b : Crypto.Secp256k1.PublicKey.ARM64.output (KeyCall.child keyBase s) = Crypto.Secp256k1.PublicKey.ARM64.output s := by
    rw [Crypto.Secp256k1.PublicKey.ARM64.output,KeyCall.child,view_reg]; rfl
  have stack : workArea (KeyCall.child keyBase s) = workArea s := rfl
  have ia : input s = ⟨131072,32⟩ := by rw [input,m.src]
  have ob : Crypto.Secp256k1.PublicKey.ARM64.output s = ⟨917600,33⟩ := by rw [Crypto.Secp256k1.PublicKey.ARM64.output,m.dst]
  have area : workArea s = ⟨916192,1312⟩ := by rw [Crypto.Secp256k1.PublicKey.ARM64.frame,m.stack]; rfl
  refine ⟨?_,values,?_,m.back⟩
  · refine ⟨m.pc,m.live,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,orderWord,m.loaded⟩
    · change s.spAligned = true
      rw [State.spAligned,m.stack]
      decide
    · rw [a]
      apply m.read _ _ (fun _ h => .inl (.inl h))
      all_goals rw [ia]; first | decide +kernel | unfold Region.Valid; decide +kernel
    · rw [b]
      apply m.write _ _ (fun _ h => .inr h)
      all_goals rw [ob]; first | decide +kernel | unfold Region.Valid; decide +kernel
    · rw [stack]
      apply m.read _ _ (fun _ h => .inr (.inl h))
      all_goals rw [area]; first | decide +kernel | unfold Region.Valid; decide +kernel
    · rw [stack]
      apply m.write _ _ (fun _ h => .inl h)
      all_goals rw [area]; first | decide +kernel | unfold Region.Valid; decide +kernel
    · apply m.read _ _ (fun _ h => .inl (.inr (.inl h)))
      all_goals first | decide +kernel | unfold Region.Valid; decide +kernel
    all_goals simp only [stack,a,b,ia,ob,area]; apply separated; decide +kernel
  · refine ⟨?_,by decide +kernel,by decide +kernel,?_,?_,?_,?_⟩
    · change 1312 ≤ s.sp.toNat
      rw [m.stack]; decide
    · unfold Region.Valid; decide +kernel
    · unfold Region.Valid; decide +kernel
    all_goals rw [stack,area]; apply separated; decide +kernel

theorem start_access : StartAccess plan cpu :=
  ⟨zero_loan,fun _ _ run => ⟨⟨(mounted (g := zero_loan) run).ready⟩⟩⟩

end Discv5.Init.ARM64.Example
