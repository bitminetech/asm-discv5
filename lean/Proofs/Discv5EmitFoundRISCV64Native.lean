import Proofs.Discv5EmitFoundRISCV64Public
import Models.Discv5EmitFoundRISCV64Native

namespace Discv5.EmitFound.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Encoding link)

private theorem action_retire {site : Discv5.LogDistance.RISCV64.Site}
    (member : site ∈ Discv5.Action.RISCV64.sites) :
    Discv5.Action.RISCV64.retireDecoded site.encoding.width site.instr =
      retireDecoded site.encoding.width site.instr := by
  simp only [Discv5.Action.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private def convert : Discv5.LoadBE.RISCV64.Encoding → Encoding
  | .compressed w => .compressed w
  | .base w => .base w

private theorem converted_fetch (e : Discv5.LoadBE.RISCV64.Encoding) :
    (convert e).fetchResult = e.fetchResult := by cases e <;> rfl
private theorem converted_decode (e : Discv5.LoadBE.RISCV64.Encoding) :
    (convert e).decode = e.decode := by cases e <;> rfl
private theorem converted_width (e : Discv5.LoadBE.RISCV64.Encoding) :
    (convert e).width = e.width := by cases e <;> rfl

private theorem copy_retire {site : Discv5.LoadBE.RISCV64.Site}
    (member : site ∈ Discv5.Copy.RISCV64.sites) :
    Discv5.Copy.RISCV64.retireDecoded site.encoding.width site.instr =
      retireDecoded site.encoding.width site.instr := by
  simp only [Discv5.Copy.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem zero_retire {site : Discv5.LoadBE.RISCV64.Site}
    (member : site ∈ Discv5.Zero.RISCV64.sites) :
    Discv5.StoreBE.RISCV64.retireDecoded site.encoding.width site.instr =
      retireDecoded site.encoding.width site.instr := by
  simp only [Discv5.Zero.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem NativeRun.append {stop : Address} {s t u : Machine} {n m : Nat}
    (a : NativeRun stop s n t) (b : NativeRun stop t m u) : NativeRun stop s (n+m) u := by
  induction a with
  | done => simpa using b
  | next away step tail ih => simpa [Nat.succ_add] using NativeRun.next away step (ih b)

theorem body_native {base stop : Address} {s t : Machine} {trace : List Discv5.Bucket.RISCV64.Access}
    (body : BodyReplay base stop s trace t) : NativeRun stop s trace.length t := by
  induction body with
  | done => exact .done _
  | next site member pc away fetched decoded retired tail ih =>
    apply NativeRun.next ?_ (.step site.encoding site.instr fetched decoded retired) ih
    intro same
    exact away (Option.some.inj (pc.symm.trans same))

private theorem action_native {base stop localStop : Address} {s t : Machine}
    {trace : List Discv5.Bucket.RISCV64.Access}
    (away : ∀ site ∈ Discv5.Action.RISCV64.sites, base + BitVec.ofNat 64 site.offset ≠ stop)
    (body : Discv5.Action.RISCV64.Replay base localStop s trace t) : NativeRun stop s trace.length t := by
  induction body with
  | done => exact .done _
  | next site member pc _ fetched decoded retired tail ih =>
    apply NativeRun.next ?_ (.step site.encoding site.instr fetched decoded ?_) ih
    · intro same
      exact away site member (Option.some.inj (pc.symm.trans same))
    · rw [← action_retire member]
      exact retired

private theorem copy_native {base stop : Address} {s t : Machine}
    {trace : List Discv5.Copy.RISCV64.Access}
    (away : ∀ site ∈ Discv5.Copy.RISCV64.sites, base + BitVec.ofNat 64 site.offset ≠ stop)
    (body : Discv5.Copy.RISCV64.Retires base s trace t) : NativeRun stop s trace.length t := by
  induction body with
  | done => exact .done _
  | next site member pc fetched decoded retired kept tail ih =>
    apply NativeRun.next ?_ (.step (convert site.encoding) site.instr ?_ ?_ ?_) ih
    · intro same
      exact away site member (Option.some.inj (pc.symm.trans same))
    · rw [converted_fetch]; exact fetched
    · rw [converted_decode]; exact decoded
    · rw [converted_width, ← copy_retire member]; exact retired

private theorem zero_native {base stop localStop : Address} {s t : Machine}
    {trace : List Discv5.Zero.RISCV64.Access}
    (away : ∀ site ∈ Discv5.Zero.RISCV64.sites, base + BitVec.ofNat 64 site.offset ≠ stop)
    (body : Discv5.Zero.RISCV64.Retires base localStop s trace t) : NativeRun stop s trace.length t := by
  induction body with
  | done => exact .done _
  | next site member pc _ fetched decoded retired kept tail ih =>
    apply NativeRun.next ?_ (.step (convert site.encoding) site.instr ?_ ?_ ?_) ih
    · intro same
      exact away site member (Option.some.inj (pc.symm.trans same))
    · rw [converted_fetch]; exact fetched
    · rw [converted_decode]; exact decoded
    · rw [converted_width, ← zero_retire member]; exact retired

private theorem in_region {base : Address} {size off : Nat}
    (valid : (Region.mk base size).Valid) (bound : off < size) :
    (Region.mk base size).Contains (base + BitVec.ofNat 64 off) := by
  change base.toNat + size ≤ 2^64 at valid
  simp only [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show off < 2^64 by omega),
    Nat.mod_eq_of_lt (show base.toNat + off < 2^64 by omega)]
  omega

private theorem zero_bound {site : Discv5.LoadBE.RISCV64.Site}
    (member : site ∈ Discv5.Zero.RISCV64.sites) : site.offset < 16 := by
  simp only [Discv5.Zero.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem action_away {p : Discv5.Bucket.RISCV64.Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) : ∀ site ∈ Discv5.Action.RISCV64.sites,
      actionPC base + BitVec.ofNat 64 site.offset ≠ link s := by
  intro site member equal
  apply entry.linkApart.1
  apply Or.inr; apply Or.inl; apply Or.inl
  rw [← equal]
  apply in_region entry.actionValid
  have h := (Discv5.Action.RISCV64.geometry member).2.2
  omega

private theorem zero_away {p : Discv5.Bucket.RISCV64.Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) : ∀ site ∈ Discv5.Zero.RISCV64.sites,
      Discv5.Action.RISCV64.target (actionPC base) + BitVec.ofNat 64 site.offset ≠ link s := by
  intro site member equal
  apply entry.linkApart.1
  apply Or.inr; apply Or.inl; apply Or.inr
  rw [← equal]
  apply in_region entry.zeroValid
  exact zero_bound member

private theorem copy_away {p : Discv5.Bucket.RISCV64.Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) : ∀ site ∈ Discv5.Copy.RISCV64.sites,
      copyPC base + BitVec.ofNat 64 site.offset ≠ link s := by
  intro site member equal
  apply entry.linkApart.1
  apply Or.inr; apply Or.inr
  rw [← equal]
  apply in_region entry.copyValid
  exact Discv5.Copy.RISCV64.siteBound member

private theorem action_completed_native {base stop : Address} {s t : Machine}
    {trace : Discv5.Action.RISCV64.Transcript}
    (away : ∀ site ∈ Discv5.Action.RISCV64.sites, base + BitVec.ofNat 64 site.offset ≠ stop)
    (zeroAway : ∀ site ∈ Discv5.Zero.RISCV64.sites,
      Discv5.Action.RISCV64.target base + BitVec.ofNat 64 site.offset ≠ stop)
    (done : Discv5.Action.RISCV64.Completed base s t trace) : NativeRun stop s trace.length t := by
  cases done with
  | rejected body _ =>
    exact action_native away body
  | appended before _ _ zero after _ =>
    obtain ⟨retired, _⟩ := zero
    have run := (action_native away before).append ((zero_native zeroAway retired).append (action_native away after))
    simpa [Discv5.Action.RISCV64.Transcript.length, Discv5.Action.RISCV64.Transcript.body,
      Discv5.Action.RISCV64.Transcript.child, List.length_append, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using run

theorem completed_native {p : Discv5.Bucket.RISCV64.Placement} {s t : Machine} {actual : Nat}
    {base : Address} {trace : Transcript} (entry : Entry p actual s base)
    (done : Completed base s t trace) : NativeRun (link s) s trace.length t := by
  cases done with
  | dropped before _ _ action _ branch _ _ after _ =>
    have run := (body_native before).append ((action_completed_native (action_away entry) (zero_away entry) action).append
      ((body_native branch).append (body_native after)))
    simpa [Transcript.length, Transcript.body, Transcript.copy, List.length_append, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm] using run
  | emitted before _ _ action _ identifier _ _ copied record _ _ copied2 after _ =>
    have run := (body_native before).append ((action_completed_native (action_away entry) (zero_away entry) action).append
      ((body_native identifier).append ((copy_native (copy_away entry) copied.retires).append
      ((body_native record).append ((copy_native (copy_away entry) copied2.retires).append (body_native after))))))
    simpa [Transcript.length, Transcript.body, Transcript.copy, List.length_append, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm] using run

end Discv5.EmitFound.RISCV64
