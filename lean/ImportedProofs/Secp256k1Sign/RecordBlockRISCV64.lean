import ImportedProofs.Secp256k1Sign.RecordLocalRISCV64

namespace Discv5.RecordBuild.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site)

def advanceSite (s : CPU) (site : Site) : CPU :=
  match aesInstruction (site.encoding.width, site.instr) with
  | some op => op.step s
  | none => s

theorem local_path_of_prefixes {linked : LinkLayout} {base : Addr} {s : CPU} {block : List Site}
    (grant : ∀ before site after, block = before ++ site :: after →
      ∃ op, VirtualLocalAt linked base (before.foldl advanceSite s) site op) :
    LogicalLocalPath linked base s block (block.foldl advanceSite s) := by
  induction block generalizing s with
  | nil => exact .nil s
  | cons site rest ih =>
    obtain ⟨op, head⟩ := grant [] site rest rfl
    have next : advanceSite s site = op.step s := by
      simp [advanceSite, head.projection]
    have tail : ∀ before current after, rest = before ++ current :: after →
        ∃ op', VirtualLocalAt linked base (before.foldl advanceSite (advanceSite s site)) current op' := by
      intro before current after split
      exact grant (site :: before) current after (congrArg (site :: ·) split)
    have ran := ih tail
    rw [next] at ran
    change LogicalLocalPath linked base s (site :: rest) (rest.foldl advanceSite (advanceSite s site))
    rw [next]
    exact .cons head ran

theorem local_path_of_indexed {linked : LinkLayout} {base : Addr} {s : CPU} {block : List Site}
    (grant : ∀ i : Fin block.length,
      ∃ op, VirtualLocalAt linked base ((block.take i.val).foldl advanceSite s) block[i.val] op) :
    LogicalLocalPath linked base s block (block.foldl advanceSite s) := by
  apply local_path_of_prefixes
  intro before site after split
  have fit : before.length < block.length := by
    simp [split]
  have head : block[before.length] = site := by
    subst block
    simp
  have prefixEq : block.take before.length = before := by
    subst block
    simp
  obtain ⟨op, atSite⟩ := grant ⟨before.length, fit⟩
  rw [head, prefixEq] at atSite
  exact ⟨op, atSite⟩

theorem fold_projected_ops {s : CPU} {block : List Site} {operations : List Crypto.AES128CTR.RISCV64.Op}
    (listed : block.map (fun site =>
      aesInstruction (site.encoding.width, site.instr)) =
        operations.map some) :
    block.foldl advanceSite s = operations.foldl (fun state op => op.step state) s := by
  induction block generalizing s operations with
  | nil =>
    cases operations with
    | nil => rfl
    | cons op tail => simp at listed
  | cons site rest ih =>
    cases operations with
    | nil => simp at listed
    | cons op tail =>
      simp only [List.map_cons, List.cons.injEq] at listed
      obtain ⟨first, remaining⟩ := listed
      have step : advanceSite s site = op.step s := by
        unfold advanceSite
        cases projected : aesInstruction (site.encoding.width, site.instr) with
        | none => simp [projected] at first
        | some decoded =>
          simp [projected] at first
          exact congrArg (fun ins : Crypto.AES128CTR.RISCV64.Op => ins.step s) first
      simp only [List.foldl_cons, step]
      exact ih remaining

theorem entry_fold (s : CPU) (layout : LinkLayout) :
    (entryPrefix layout).foldl advanceSite s = openedState s := by
  have projected := entry_projection layout
  rw [← List.map_map] at projected
  rw [fold_projected_ops projected, List.foldl_map]
  exact entry_execution s

theorem entry_path (layout : LinkLayout) (base : Addr) (s : CPU)
    (grant : ∀ i : Fin (entryPrefix layout).length,
      ∃ op, VirtualLocalAt layout base (((entryPrefix layout).take i.val).foldl advanceSite s)
        (entryPrefix layout)[i.val] op) :
    LogicalLocalPath layout base s (entryPrefix layout) (openedState s) := by
  rw [← entry_fold s layout]
  exact local_path_of_indexed grant

end Discv5.RecordBuild.RISCV64
