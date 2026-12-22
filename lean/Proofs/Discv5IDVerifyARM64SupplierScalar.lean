import ImportedProofs.Discv5MessageDecrypt.ARM64.OpenEntry
import Proofs.Discv5IDVerifyARM64SupplierPoints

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

open Crypto.Secp256k1.Verify (NativeWindow work inverseN orderRecord)
open Crypto.Secp256k1.Verify.ARM64 (framed destination primePool PointContext ScalarContext)
open Crypto.Secp256k1.ModPow.ARM64 (wrapperCode multiplierCode)
open Crypto.Secp256k1.Sign (order)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.P256.ModPow (encodeMont)

theorem order_window (b : Addr) :
    orderRecord (b + 4792#64) = regionSlice (pool b) 104 104 := by
  change (⟨b + 4792#64,104⟩ : Region) = ⟨b + 4688#64 + 104#64,104⟩
  rw [BitVec.add_assoc]; rfl

theorem exponent_window (b : Addr) :
    (⟨b + 0x13e0#64,32⟩ : Region) = regionSlice (pool b) 400 32 := by
  change (⟨b + 5088#64,32⟩ : Region) = ⟨b + 4688#64 + 400#64,32⟩
  rw [BitVec.add_assoc]; rfl

theorem Site.scalar (z : Site base t) (tab : Table t.mem base) :
    ScalarContext base (localSP t) (base + 4792#64) (framed t) := by
  have data := tab.transfer (n := (framed t).mem) z.loaded.table.valid z.pool_kept
  have r := z.pool_read 104 104 (by decide)
  rw [← order_window] at r
  have e := z.pool_read 400 32 (by decide)
  rw [← exponent_window] at e
  have align := z.aligned
  refine ⟨z.points data,⟨⟨z.geom.space,r.valid,?_,?_⟩,⟨?_,?_⟩,?_,e.valid,?_,?_,?_⟩,r,e,
    fun i binary => z.framed_code (.scalar i) binary,
    fun i binary => z.code_clear (.scalar i) binary⟩
  · rw [order_window]; exact z.access.work_in.away (z.pool_clear 104 104 (by decide))
  · bv_omega
  · have h := data.modulus
    rw [primePool,BitVec.add_assoc] at h
    exact h
  · have h := data.inverse
    rw [primePool,BitVec.add_assoc] at h
    rw [BitVec.add_assoc]
    exact h
  · have h := data.one
    rw [primePool,BitVec.add_assoc] at h
    rw [BitVec.add_assoc]
    exact h
  · rw [exponent_window]; exact z.access.work_in.away (z.pool_clear 400 32 (by decide))
  · bv_omega
  · have h := data.exponent
    rw [primePool,BitVec.add_assoc] at h
    exact h

theorem Site.ready (z : Site base t) (tab : Table t.mem base) :
    Invocation base t :=
  z.invocation (z.lift tab.field) (z.scalar tab)

theorem at_call (entry : CallerEntry layout s) (h : Hashed s u)
    (loader : Loader layout s) (tab : Table s.mem (verifyAddress s.pc layout)) :
    Invocation (verifyAddress s.pc layout)
      (project (verifyAddress s.pc layout) (verifyChild layout s u)) := by
  have site := prepared_site entry h loader tab.toLiterals
  apply site.ready
  apply Table.projected
  rw [(prepareVerify entry h).2.2.1]
  exact tab.transfer site.loaded.table.valid
    (fun p hit => h.outside p (fun st => loader.separate p
      ⟨st,table_inside loader.readable.valid hit⟩))

theorem materialized (entry : CallerEntry layout s) (h : Hashed s u)
    (loader : Loader layout s) (p : Addr)
    (hit : (borrowScope (verifyAddress s.pc layout) (verifyChild layout s u)).protected p) :
    (verifyChild layout s u).mem.isLazyFree p = false := by
  obtain ⟨_,regs,mem,_⟩ := prepareVerify entry h
  have a := child_access entry h regs mem
  have read : Readable (verifyChild layout s u).mem (region (verifyAddress s.pc layout)) := by
    rw [mem]
    exact ⟨loader.readable.valid,fun q hq => h.readable _ _ (loader.readable.bytes _ hq)⟩
  apply Discv5.MessageDecrypt.ARM64.readable_materialized
    (region := ⟨p,1⟩) (inside := by simp only [Region.Contains]; omega)
  refine ⟨by simp only [Region.Valid]; omega,?_⟩
  intro q hq
  have eq : q = p := by
    simp only [Region.Contains] at hq
    apply BitVec.eq_of_toNat_eq
    omega
  subst q
  rcases hit with (code|table|key|hash|sig)|(work|result)
  · exact read.bytes _ (text_inside read.valid code)
  · exact read.bytes _ (table_inside read.valid table)
  · exact a.key.bytes _ key
  · exact a.hash.bytes _ hash
  · exact a.sig.bytes _ sig
  · exact a.workspace.bytes _ work
  · exact a.result.bytes _ result

noncomputable def prepare (entry : CallerEntry layout s) (h : Hashed s u)
    (loader : Loader layout s) (tab : Table s.mem (verifyAddress s.pc layout))
    (fpcr : BitVec 32) : Prepared layout s u (verifyAddress s.pc layout) :=
  ⟨entry,h,rfl,loader.readable.valid,materialized entry h loader,fpcr,at_call entry h loader tab⟩

end Discv5.IDVerify.Supplier.ARM64
