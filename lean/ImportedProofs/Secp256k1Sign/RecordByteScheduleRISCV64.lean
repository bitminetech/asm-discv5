import Equal.Discv5RLPBytesRISCV64
import ImportedProofs.Discv5ReseedRISCV64.CopySchedule

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

namespace Discv5.RLPBytes.RISCV64.Scheduled

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement virtualMemory)
open Discv5.StoreBE (bitCount)


open Discv5.Reseed.RISCV64
variable {layout : TranslatedMemory} {ram : Address → Prop}
  {p : Placement} {base : Address} {initial s t : Machine} {events : List Access}

structure Authority (layout : TranslatedMemory) (ram : Address → Prop)
    (p : Placement) (base : Address) (initial : Machine) : Prop where
  ordinary : ∀ a, ram a → p.ordinary a
  code : ∀ (w : PeerWrite layout ram) i, i < Image.riscv64Bytes.length →
    p.physical (base + BitVec.ofNat 64 i) ≠ w.physical
  source : ∀ (w : PeerWrite layout ram) a, (input initial).Contains a → p.physical a ≠ w.physical
  data : ∀ (w : PeerWrite layout ram) a, (output p initial).Contains a →
    p.physical a ≠ w.physical

theorem Authority.edits (auth : Authority layout ram p base initial)
    (history : List (Option (PeerWrite layout ram))) :
    ∃ d : Edit p base initial, ∀ m, d.atState m = applyHistory history m := by
  induction history with
  | nil => exact ⟨⟨id, fun _ h => h, fun _ _ _ _ => rfl⟩, fun _ => rfl⟩
  | cons peer tail ih =>
    obtain ⟨d, same⟩ := ih
    cases peer with
    | none => exact ⟨d, same⟩
    | some w =>
      refine ⟨⟨fun m => (d.update m).insert w.physical.toNat w.byte, ?_, ?_⟩, ?_⟩
      · intro m ctx
        have c := d.stable m ctx
        refine ⟨⟨c.kept.protectedRegisters, c.kept.tags, c.kept.effects, c.kept.counter, c.kept.choice⟩,
          c.machine.trans (RAMFrame.insert (auth.ordinary _ w.writable) w.byte), ?_, ?_⟩
        · intro i hi
          let a := base + BitVec.ofNat 64 i
          have ne : w.physical.toNat ≠ (p.physical a).toNat :=
            fun eq => auth.code w i hi (BitVec.eq_of_toNat_eq eq.symm)
          change ((d.update m.mem).insert w.physical.toNat w.byte)[(p.physical a).toNat]?.getD 0 = _
          rw [Std.ExtHashMap.getElem?_insert]
          simpa only [beq_iff_eq, if_neg ne] using c.code i hi
        · intro a hit
          have ne : w.physical.toNat ≠ (p.physical a).toNat :=
            fun eq => auth.source w a hit (BitVec.eq_of_toNat_eq eq.symm)
          change ((d.update m.mem).insert w.physical.toNat w.byte)[(p.physical a).toNat]?.getD 0 = _
          rw [Std.ExtHashMap.getElem?_insert]
          simpa only [beq_iff_eq, if_neg ne] using c.inputStable a hit
      · intro m a byte inside
        have ne : (p.physical a).toNat ≠ w.physical.toNat :=
          fun eq => auth.data w a inside (BitVec.eq_of_toNat_eq eq)
        dsimp only
        rw [d.commute _ _ _ inside]
        apply Std.ExtHashMap.ext_getElem?
        intro k
        simp only [Std.ExtHashMap.getElem?_insert, beq_iff_eq]
        by_cases h : w.physical.toNat = k
        · subst k
          simp [ne]
        · simp [h]
      · intro m
        rw [applyHistory, ← same]
        rfl

inductive Interleaved (layout : TranslatedMemory) (ram : Address → Prop)
    (p : Placement) (base : Address) :
    Machine → List (Option (PeerWrite layout ram)) → List Access → Machine → Prop where
  | nil (m) : Interleaved layout ram p base m [] [] m
  | cons {m next out peer peers event tail}
      (step : Retires p base (applyPeer m peer) [event] next)
      (rest : Interleaved layout ram p base next peers tail out) :
      Interleaved layout ram p base m (peer :: peers) (event :: tail) out

theorem Interleaved.append {a b c : Machine} {xs ys : List Access}
    {ps qs : List (Option (PeerWrite layout ram))}
    (first : Interleaved layout ram p base a ps xs b)
    (last : Interleaved layout ram p base b qs ys c) :
    Interleaved layout ram p base a (ps ++ qs) (xs ++ ys) c := by
  induction first with
  | nil => exact last
  | cons step _ ih => exact .cons step (ih last)

theorem Spine.schedule (run : Spine p base initial s events t)
    (auth : Authority layout ram p base initial)
    (peers past : List (Option (PeerWrite layout ram))) (count : peers.length = events.length) :
    Interleaved layout ram p base (applyHistory past s) peers events
      (applyHistory (peers.reverse ++ past) t) := by
  induction run generalizing peers past with
  | done =>
    have empty : peers = [] := by simpa using count
    subst peers
    exact .nil _
  | @one m next event step =>
    match peers with
    | [] => simp at count
    | [peer] =>
      obtain ⟨d, acts⟩ := auth.edits (peer :: past)
      have first := step d
      rw [acts, acts] at first
      exact .cons first.retires (.nil _)
    | _ :: _ :: _ => simp at count
  | @trans m next out a b _ _ left right =>
    rw [List.length_append] at count
    have l := left (peers.take a.length) past (by rw [List.length_take, count, Nat.min_eq_left (by omega)])
    have r := right (peers.drop a.length) ((peers.take a.length).reverse ++ past)
      (by rw [List.length_drop, count]; omega)
    have combined := l.append r
    rw [List.take_append_drop, ← List.append_assoc, ← List.reverse_append,
      List.take_append_drop] at combined
    exact combined

theorem text_offset (valid : (textRegion base).Valid) {i : Nat} (hi : i < 112) :
    (textRegion base).Contains (base + BitVec.ofNat 64 i) := by
  change base.toNat + 112 ≤ 2^64 at valid
  simp only [Region.Contains, textRegion, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show base.toNat + i < 2^64 by omega)]
  omega

theorem pcs (valid : (textRegion base).Valid) (run : Retires p base s events t) :
    ∀ ev ∈ events, (textRegion base).Contains ev.pc := by
  induction run with
  | done => simp
  | next site member _ _ _ _ _ _ _ ih =>
    intro ev h
    rcases List.mem_cons.mp h with rfl | rest
    · exact text_offset valid (i := site.offset) (by have := (site_geometry member).2.2; omega)
    · exact ih ev rest

structure Run (layout : TranslatedMemory) (ram : Address → Prop) (p : Placement) (base : Address)
    (m : Machine) (peers : List (Option (PeerWrite layout ram))) (out : Machine) : Prop where
  entry : Entry p m base
  path : Interleaved layout ram p base m peers (callTrace p m base) out
  serial : ∃ last, Completed p base m last (callTrace p m base) ∧
    out = applyHistory peers.reverse last

theorem execute (entry : Entry p s base) (auth : Authority layout ram p base s) :
    ∃ last, Completed p base s last (callTrace p s base) ∧ Retains s last ∧
      (callTrace p s base).length ≤ 79 + 7 * (inputValue s).toNat ∧
      ∀ peers : List (Option (PeerWrite layout ram)), peers.length = (callTrace p s base).length →
        Run layout ram p base s peers (applyHistory peers.reverse last) := by
  obtain ⟨last, path, ret, _⟩ := uniform_replay entry
  have complete : Completed p base s last (callTrace p s base) :=
    ⟨path.serial.retires, ret, fun ev seen eq => entry.linkOutside (eq ▸ pcs entry.codeExtent path.serial.retires ev seen)⟩
  obtain ⟨_, _, _, bound, unique⟩ :=
    _root_.RISCV64.discv5_rlp_bytes.equal.termination p s base entry
  refine ⟨last, complete, path.serial.present, (unique _ _ complete).2.symm ▸ bound, ?_⟩
  intro peers count
  refine ⟨entry, ?_, last, complete, rfl⟩
  simpa only [List.append_nil, applyHistory] using path.schedule auth peers [] count

end Discv5.RLPBytes.RISCV64.Scheduled
namespace Discv5.RecordBuild.RISCV64
open Discv5.RLPBytes.RISCV64
open Discv5.RLPBytes.RISCV64.Scheduled
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite applyHistory)

theorem byte_schedule {layout : TranslatedMemory} {ram : BitVec 64 → Prop}
    {p : Placement} {base : BitVec 64} {s t : Machine} {events : List Access}
    (entry : Entry p s base) (auth : Authority layout ram p base s)
    (done : Completed p base s t events)
    (peers : List (Option (PeerWrite layout ram))) (ticks : peers.length = events.length) :
    Retains s t ∧ Interleaved layout ram p base s peers events (applyHistory peers.reverse t) := by
  obtain ⟨last,complete,slots,_,schedule⟩ := Discv5.RLPBytes.RISCV64.Scheduled.execute entry auth
  obtain ⟨_,_,_,_,unique⟩ :=
    _root_.RISCV64.discv5_rlp_bytes.equal.termination p s base entry
  have a := unique _ _ complete
  have b := unique _ _ done
  have same : t = last := b.1.trans a.1.symm
  have trace := b.2.trans a.2.symm
  subst t
  rw [trace] at ticks ⊢
  exact ⟨slots,(schedule peers ticks).path⟩

end Discv5.RecordBuild.RISCV64
