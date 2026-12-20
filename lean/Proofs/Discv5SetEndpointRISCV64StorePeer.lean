import Proofs.Discv5SetEndpointRISCV64Footprint
import Proofs.Discv5SetEndpointRISCV64Children

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

/-- An actual suffix of the linked byte-store child can replay after an
outside-loan peer byte patch, preserving its observations and terminal state. -/
theorem store_peer_suffix {p : Placement} {initial s middle t : Machine} {base peer : Address}
    {trace before after : List Discv5.StoreBE.RISCV64.Access} {byte : BitVec 8}
    (ready : Discv5.StoreBE.RISCV64.Entry (storePlacement p) (storeBEPC base) s)
    (done : Discv5.StoreBE.RISCV64.Call (storeBEPC base) s t trace)
    (pre : Discv5.StoreBE.RISCV64.Retires (storeBEPC base) s before middle)
    (post : Discv5.StoreBE.RISCV64.Retires (storeBEPC base) middle after t)
    (split : trace = before ++ after) (ordinary : p.ordinary peer)
    (outInside : ∀ a, (Discv5.StoreBE.RISCV64.output s).Contains a → Writable initial a)
    (away : ∀ a, Protected initial base a → p.physical a ≠ peer) :
    Discv5.StoreBE.RISCV64.Retires (storeBEPC base)
      (Discv5.StoreBE.RISCV64.patchRAM middle peer byte) after
      (Discv5.StoreBE.RISCV64.patchRAM t peer byte) := by
  have codeAway : ∀ a, (Discv5.StoreBE.RISCV64.codeRegion (storeBEPC base)).Contains a →
      (storePlacement p).physical a ≠ peer := by
    intro a inside
    exact away a (.inl (store_code_inside inside))
  have outAway : ¬ Discv5.StoreBE.RISCV64.outputBacking (storePlacement p) s peer.toNat := by
    intro hit
    obtain ⟨i,fit,same⟩ := hit
    have inside : (Discv5.StoreBE.RISCV64.output s).Contains
        (Discv5.StoreBE.RISCV64.pointer s + BitVec.ofNat 64 i) := by
      exact offset_in_region ready.outputFit fit
    have apart := away _ (.inr (.inr (outInside _ inside)))
    apply apart
    exact (BitVec.eq_of_toNat_eq same.symm)
  exact (_root_.RISCV64.discv5_store_be.equal.concurrency (storePlacement p) (storeBEPC base) s t trace ready done).2
    middle before after pre post split peer byte ordinary codeAway outAway

theorem copy_peer_suffix {p : Placement} {initial s middle t : Machine} {base peer : Address}
    {trace before after : List Discv5.Copy.RISCV64.Access} {byte : BitVec 8}
    (ready : Discv5.Copy.RISCV64.Entry (Discv5.EntrySet.RISCV64.copyPlacement p)
      (Discv5.EntrySet.RISCV64.copyPC (entrySetPC base)) s)
    (done : Discv5.Copy.RISCV64.Call (Discv5.EntrySet.RISCV64.copyPC (entrySetPC base)) s t trace)
    (pre : Discv5.Copy.RISCV64.Retires (Discv5.EntrySet.RISCV64.copyPC (entrySetPC base)) s before middle)
    (post : Discv5.Copy.RISCV64.Retires (Discv5.EntrySet.RISCV64.copyPC (entrySetPC base)) middle after t)
    (split : trace = before ++ after) (ordinary : p.ordinary peer)
    (inputInside : ∀ a, (Discv5.Copy.RISCV64.input s).Contains a → Protected initial base a)
    (outInside : ∀ a, (Discv5.Copy.RISCV64.output s).Contains a → Writable initial a)
    (away : ∀ a, Protected initial base a → p.physical a ≠ peer) :
    Discv5.Copy.RISCV64.Retires (Discv5.EntrySet.RISCV64.copyPC (entrySetPC base))
      (Discv5.StoreBE.RISCV64.patchRAM middle peer byte) after
      (Discv5.StoreBE.RISCV64.patchRAM t peer byte) := by
  have codeAway : ∀ a, (Discv5.Copy.RISCV64.codeRegion (Discv5.EntrySet.RISCV64.copyPC (entrySetPC base))).Contains a →
      (Discv5.EntrySet.RISCV64.copyPlacement p).physical a ≠ peer := by
    intro a inside
    apply away a
    left
    refine ⟨copyCode base,by simp [codeRegions],?_⟩
    simpa [copyCode,Discv5.Copy.RISCV64.codeRegion,Discv5.Copy.Image.riscv64] using inside
  have inputAway : ∀ a, (Discv5.Copy.RISCV64.input s).Contains a →
      (Discv5.EntrySet.RISCV64.copyPlacement p).physical a ≠ peer := by
    intro a inside
    exact away a (inputInside a inside)
  have outAway : ¬Discv5.Copy.RISCV64.outputBacking (Discv5.EntrySet.RISCV64.copyPlacement p) s peer.toNat := by
    intro hit
    obtain ⟨i,fit,same⟩ := hit
    have inside : (Discv5.Copy.RISCV64.output s).Contains
        (Discv5.Copy.RISCV64.pointer s + BitVec.ofNat 64 i) := offset_in_region ready.outputFit fit
    have apart := away _ (.inr (.inr (outInside _ inside)))
    apply apart
    exact BitVec.eq_of_toNat_eq same.symm
  exact _root_.RISCV64.discv5_copy.equal.concurrency (Discv5.EntrySet.RISCV64.copyPlacement p)
    (Discv5.EntrySet.RISCV64.copyPC (entrySetPC base)) s t trace ready done
    middle before after pre post split peer byte ordinary codeAway inputAway outAway

/-- The peer-patched store suffix is also a sequence of genuine native
retirements, with exactly the original number of observed events. -/
theorem store_peer_native_suffix {p : Placement} {initial s middle t : Machine} {base peer : Address}
    {trace before after : List Discv5.StoreBE.RISCV64.Access} {byte : BitVec 8}
    (ready : Discv5.StoreBE.RISCV64.Entry (storePlacement p) (storeBEPC base) s)
    (done : Discv5.StoreBE.RISCV64.Call (storeBEPC base) s t trace)
    (pre : Discv5.StoreBE.RISCV64.Retires (storeBEPC base) s before middle)
    (post : Discv5.StoreBE.RISCV64.Retires (storeBEPC base) middle after t)
    (split : trace = before ++ after) (ordinary : p.ordinary peer)
    (outInside : ∀ a, (Discv5.StoreBE.RISCV64.output s).Contains a → Writable initial a)
    (away : ∀ a, Protected initial base a → p.physical a ≠ peer) :
    NativeRetires (Discv5.StoreBE.RISCV64.patchRAM middle peer byte) after.length
      (Discv5.StoreBE.RISCV64.patchRAM t peer byte) :=
  store_native (store_peer_suffix ready done pre post split ordinary outInside away)

/-- The same concrete retirement property holds for the linked copy suffix. -/
theorem copy_peer_native_suffix {p : Placement} {initial s middle t : Machine} {base peer : Address}
    {trace before after : List Discv5.Copy.RISCV64.Access} {byte : BitVec 8}
    (ready : Discv5.Copy.RISCV64.Entry (Discv5.EntrySet.RISCV64.copyPlacement p)
      (Discv5.EntrySet.RISCV64.copyPC (entrySetPC base)) s)
    (done : Discv5.Copy.RISCV64.Call (Discv5.EntrySet.RISCV64.copyPC (entrySetPC base)) s t trace)
    (pre : Discv5.Copy.RISCV64.Retires (Discv5.EntrySet.RISCV64.copyPC (entrySetPC base)) s before middle)
    (post : Discv5.Copy.RISCV64.Retires (Discv5.EntrySet.RISCV64.copyPC (entrySetPC base)) middle after t)
    (split : trace = before ++ after) (ordinary : p.ordinary peer)
    (inputInside : ∀ a, (Discv5.Copy.RISCV64.input s).Contains a → Protected initial base a)
    (outInside : ∀ a, (Discv5.Copy.RISCV64.output s).Contains a → Writable initial a)
    (away : ∀ a, Protected initial base a → p.physical a ≠ peer) :
    NativeRetires (Discv5.StoreBE.RISCV64.patchRAM middle peer byte) after.length
      (Discv5.StoreBE.RISCV64.patchRAM t peer byte) :=
  copy_native (copy_peer_suffix ready done pre post split ordinary inputInside outInside away)

theorem store_replay_frame {p : Placement} {initial s t : Machine} {base : Address}
    {trace : List Discv5.StoreBE.RISCV64.Access}
    (frame : Frame p initial s)
    (ready : Discv5.StoreBE.RISCV64.Entry (storePlacement p) (storeBEPC base) s)
    (done : Discv5.StoreBE.RISCV64.Call (storeBEPC base) s t trace)
    (grants : ∀ e ∈ trace, StoreChildGranted p initial base e) :
    Frame p initial t ∧ Discv5.StoreBE.RISCV64.Kept s t ∧
      ∀ peer byte, PeerOutside p initial base peer → ∀ mid before after,
        Discv5.StoreBE.RISCV64.Retires (storeBEPC base) s before mid →
        Discv5.StoreBE.RISCV64.Retires (storeBEPC base) mid after t → trace = before ++ after →
        Discv5.StoreBE.RISCV64.Retires (storeBEPC base)
          (Discv5.StoreBE.RISCV64.patchRAM mid peer byte) after (Discv5.StoreBE.RISCV64.patchRAM t peer byte) := by
  have outInside : ∀ a, (Discv5.StoreBE.RISCV64.output s).Contains a → Writable initial a := by
    obtain ⟨u,canonical,_,returned,_⟩ := Discv5.StoreBE.RISCV64.fetchedCall ready.ram ready.loaded ready.codeAligned
      ready.imageFit ready.outputFit ready.atEntry ready.outputRegister ready.valueRegister ready.lengthRegister
      ready.linkRegister ready.linkAligned ready.length
    have first : ∀ e ∈ Discv5.StoreBE.RISCV64.publicTrace (storeBEPC base)
        (Discv5.StoreBE.RISCV64.pointer s) (Discv5.StoreBE.RISCV64.output s).size,
        e.pc ≠ Discv5.StoreBE.RISCV64.link s := by
      intro e seen eq
      obtain ⟨i,fit,located⟩ := Discv5.StoreBE.RISCV64.trace_pcs seen
      apply ready.returnOutside
      rw [← eq,located]
      exact offset_in_region ready.imageFit fit
    have shape := (Discv5.StoreBE.RISCV64.retires_first_unique done.retires canonical done.returns returned done.first first).2
    intro a seen
    let addr := Discv5.StoreBE.RISCV64.pointer s
    let i := a.toNat - addr.toNat
    change addr.toNat ≤ a.toNat ∧ a.toNat < addr.toNat + (Discv5.StoreBE.RISCV64.output s).size at seen
    have fit : i < (Discv5.StoreBE.RISCV64.output s).size := by unfold i; omega
    have located : addr + BitVec.ofNat 64 i = a := by
      apply BitVec.eq_of_toNat_eq
      have capacity := a.isLt
      change a.toNat < 2^64 at capacity
      have sum : addr.toNat + i = a.toNat := by unfold i; omega
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i < 2^64 by omega),
        sum,Nat.mod_eq_of_lt capacity]
    have written : a ∈ trace.filterMap Discv5.StoreBE.RISCV64.Access.write := by
      rw [shape,Discv5.StoreBE.RISCV64.trace_writes]
      exact List.mem_map.mpr ⟨i,List.mem_range.mpr fit,located⟩
    obtain ⟨e,member,event⟩ := List.mem_filterMap.mp written
    exact (grants e member).2 a event |>.1
  have kept := (_root_.RISCV64.discv5_store_be.equal.abi (storePlacement p) (storeBEPC base) s t trace ready done).1
  obtain ⟨_,_,outside,metadata⟩ := _root_.RISCV64.discv5_store_be.equal.memorySafety (storePlacement p) (storeBEPC base) s t trace ready done
  refine ⟨⟨⟨frame.stable.1.trans (store_kept kept),frame.stable.2.trans metadata⟩,?_,
      frame.present.trans (.store ready done)⟩,kept,?_⟩
  · intro phys excluded
    have childOutside : ¬Discv5.StoreBE.RISCV64.outputBacking (storePlacement p) s phys.toNat := by
      intro owns
      obtain ⟨i,fit,eq⟩ := owns
      exact excluded ⟨_,outInside _ (offset_in_region ready.outputFit fit),BitVec.eq_of_toNat_eq eq⟩
    exact (outside phys.toNat childOutside).trans (frame.outside phys excluded)
  · intro peer byte outside mid before after first last split
    exact store_peer_suffix (initial := initial) (byte := byte) ready done first last
      split outside.1 outInside outside.2

end Discv5.SetEndpoint.RISCV64
