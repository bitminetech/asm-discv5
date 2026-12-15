import ImportedProofs.Discv5ENRDecode.RISCV64.HeaderEdits

set_option linter.unusedSimpArgs false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

namespace Discv5.RLPHeader.RISCV64.Scheduled

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.StoreBE.RISCV64 (Placement patchRAM virtualMemory)
open Discv5.StoreBE (bitCount)


open Discv5.Reseed.RISCV64
variable {layout : TranslatedMemory} {ram : Address → Prop}
  {p : Placement} {base : Address} {initial s t : Machine} {events : List Access}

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
  | @one m next event _ step =>
    match peers with
    | [] => simp at count
    | [peer] =>
      obtain ⟨d, acts⟩ := auth.edits (peer :: past)
      have first := step d
      rw [acts, acts] at first
      exact .cons first (.nil _)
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

end Discv5.RLPHeader.RISCV64.Scheduled
