import Proofs.Discv5IDVerifyARM64SupplierGrants

namespace Discv5.IDVerify.Supplier.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_aligned regionSlice regionSlice_valid regionSlice_inside
  regionSlices_disjoint)
open Crypto.Secp256k1.Verify.ARM64 (privateStack borrowScope frame keyBuffer messageBuffer
  signatureBuffer resultBuffer localSP)
open Crypto.AES128GCMAE.ARM64 (Readable Writable)
open Discv5.IDVerify.ARM64
open Discv5.MessageDecrypt.ARM64 (viewMemory viewMemory_readable viewMemory_writable)
open Discv5.Imported

set_option maxRecDepth 32000
set_option maxHeartbeats 3600000

variable {layout : LinkLayout} {s t u : State} {base : Addr}

open Crypto.Secp256k1.Verify.ARM64 (Initial Launch framed primePool request Grants
  ScalarContext liftBase liftStart)

structure Site (base : Addr) (t : State) : Prop where
  access : Access t
  geom : Geometry t
  loaded : Loaded base t.mem
  launch : Launch base t
  valid : (region base).Valid
  aligned : base.toNat % 8 = 0
  input : (t.readReg64 .x0).toNat % 8 = 0
  result : (t.readReg64 .x3).toNat % 8 = 0
  apart : (privateStack t).Disjoint (region base)
  data : Grants base (localSP t) (request t) (framed t).mem

structure Loader (layout : LinkLayout) (s : State) : Prop where
  code : ∀ i, required i → (images (verifyAddress s.pc layout) i).CodeLoaded s.mem
  readable : Readable s.mem (region (verifyAddress s.pc layout))
  aligned : (verifyAddress s.pc layout).toNat % 8 = 0
  separate : (stack s).Disjoint (region (verifyAddress s.pc layout))
  key : (output s).Disjoint (callerKey s)
  sig : (output s).Disjoint (callerSignature s)
  input : (callerKey s).base.toNat % 8 = 0
  result : (output s).base.toNat % 8 = 0

theorem prepared_site (entry : CallerEntry layout s) (h : Hashed s u)
    (loader : Loader layout s) (constants : Literals s.mem (verifyAddress s.pc layout)) :
    Site (verifyAddress s.pc layout) (project (verifyAddress s.pc layout) (verifyChild layout s u)) := by
  let b := verifyAddress s.pc layout
  let child := verifyChild layout s u
  let v := project b child
  obtain ⟨_,regs,mem,_⟩ := prepareVerify entry h
  have r : VerifyRegisters s v layout := project_registers regs
  have a := prepared_access entry h b
  have g := geometry entry r loader.key loader.sig
  have loaded := prepared_loaded entry h loader.code loader.readable loader.separate
  have c : Initial b v := a.initial g r.pc r.live
  have sep : (privateStack v).Disjoint (region b) := by
    rw [stack_window r]
    exact fun p hit => loader.separate p ⟨regionSlice_inside _ _ _ entry.stackGrant.toReadable.valid
      (by change 0 + 1856 ≤ 2144; decide) p hit.1,hit.2⟩
  have apart : (privateStack v).Disjoint ⟨primePool b,464⟩ :=
    fun p hit => sep p ⟨hit.1,table_inside loader.readable.valid hit.2⟩
  have table : Literals v.mem b := by
    have raw : Literals child.mem b := by
      rw [show child.mem = u.mem from mem]
      exact constants.transfer loaded.table.valid (fun p hp => h.outside p (fun atStack =>
        loader.separate p ⟨atStack,table_inside loader.readable.valid hp⟩))
    exact ⟨⟨raw.values.square,raw.values.x,raw.values.y,raw.values.z⟩,raw.half⟩
  refine ⟨a,g,loaded,⟨c,loaded.code .wrapper trivial⟩,loader.readable.valid,loader.aligned,
    ?_,?_,sep,a.grants g c loaded table apart⟩
  · rw [r.key]; exact loader.input
  · rw [r.output]; exact loader.result

theorem Site.invocation (z : Site base t)
    (child : Crypto.Secp256k1.LiftX.ARM64.Invocation (liftBase base) (liftStart t))
    (ctx : ScalarContext base (localSP t) (base + 4792#64) (framed t)) :
    Invocation base t :=
  z.access.invocation z.geom z.launch.initial z.result z.launch.image child ctx z.data

end Discv5.IDVerify.Supplier.ARM64
