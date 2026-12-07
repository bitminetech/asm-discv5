import Proofs.Discv5ZeroRISCV64Replay
import Requirements.Discv5ZeroRISCV64

namespace Discv5.Zero.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Site Machine)
open Discv5.StoreBE.RISCV64 (Placement pointer link virtualMemory patchRAM patchRAM_commute retireDecoded)

theorem entry_patch {layout : Placement} {ordinary : Address → Prop} {base : Address}
    {s : Machine} (entry : Entry layout ordinary base s) {peer : Address} (byte : BitVec 8)
    (allowed : PeerAddress layout ordinary base s peer) : Entry layout ordinary base (patchRAM s peer byte) := by
  have regFrame := write_keeps s peer byte
  have memFrame := RAMFrame.insert (s := s) allowed.1 byte
  have env : LinuxBoundary layout ordinary (patchRAM s peer byte) base :=
    { user := entry.env.user
      profile := fun m kept => entry.env.profile m (regFrame.trans kept)
      fetchRAM := fun m kept ram => entry.env.fetchRAM m (regFrame.trans kept) (memFrame.trans ram)
      storeRAM := fun m kept ram => entry.env.storeRAM m (regFrame.trans kept) (memFrame.trans ram)
      execGrant := entry.env.execGrant
      writeGrant := entry.env.writeGrant
      ordinaryOutput := entry.env.ordinaryOutput
      disjoint := entry.env.disjoint
      distinct := entry.env.distinct }
  refine ⟨env, ?_, entry.codeValid, entry.outputValid, entry.noOverlap, entry.aligned, entry.starts,
    entry.ptr, entry.len, entry.stack, entry.returnReg, entry.returnAligned, entry.returnExecutable, entry.returnSeparate⟩
  intro i hi
  have bound : i < (code base).size := by change i < 14 at hi; change i < 16; omega
  have separate := allowed.2.1 _ (offset_in_region entry.codeValid bound)
  have separateNat : peer.toNat ≠ (layout.physical (base + BitVec.ofNat 64 i)).toNat :=
    fun same => separate (BitVec.eq_of_toNat_eq same)
  change ((s.mem.insert peer.toNat byte)[(layout.physical (base + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
  simp only [Std.ExtHashMap.getElem?_insert, beq_iff_eq, if_neg separateNat]
  exact entry.loaded i hi

private theorem patchAdvance (s : Machine) (next peer : Address) (byte : BitVec 8) :
    advance (patchRAM s peer byte) next = patchRAM (advance s next) peer byte := rfl

private theorem patchUpdate (s : Machine) (next peer : Address) (byte : BitVec 8) (r : Register)
    (value : RegisterType r) :
    update (patchRAM s peer byte) next r value = patchRAM (update s next r value) peer byte := rfl

private theorem patchJump (s : Machine) (fall next peer : Address) (byte : BitVec 8) :
    jump (patchRAM s peer byte) fall next = patchRAM (jump s fall next) peer byte := rfl

private theorem patchZeroByte (s : Machine) (next p peer : Address) (byte : BitVec 8) (apart : peer ≠ p) :
    zeroByte (patchRAM s peer byte) next p = patchRAM (zeroByte s next p) peer byte := by
  change put (patchRAM (patchRAM (put s .nextPC next) peer byte) p 0) .PC next =
    put (patchRAM (patchRAM (put s .nextPC next) p 0) peer byte) .PC next
  rw [patchRAM_commute _ _ _ _ _ apart]

private theorem round_patch (layout : Placement) (base p n peer : Address) (s : Machine)
    (byte : BitVec 8) (apart : peer ≠ layout.physical p) :
    roundStates layout base p n (patchRAM s peer byte) =
      (roundStates layout base p n s).map (fun m => patchRAM m peer byte) := by
  simp only [roundStates, patchAdvance, patchZeroByte _ _ _ _ _ apart, patchUpdate, patchJump,
    List.map_cons, List.map_nil]

private theorem end_patch (layout : Placement) (base p n peer : Address) (s : Machine)
    (byte : BitVec 8) (apart : peer ≠ layout.physical p) :
    roundEnd layout base p n (patchRAM s peer byte) = patchRAM (roundEnd layout base p n s) peer byte := by
  simp only [roundEnd, round_patch _ _ _ _ _ _ _ apart]
  rfl

theorem plan_patch (layout : Placement) (base linkAddr p peer : Address) (n : Nat) (s : Machine)
    (byte : BitVec 8) (apart : ∀ i < n, peer ≠ layout.physical (p + BitVec.ofNat 64 i)) :
    plan layout base linkAddr p n (patchRAM s peer byte) =
      (plan layout base linkAddr p n s).map (fun m => patchRAM m peer byte) := by
  induction n generalizing s p with
  | zero => simp only [plan, finishStates, patchJump, List.map_cons, List.map_nil]
  | succ n ih =>
    have head : peer ≠ layout.physical p := by simpa using apart 0 (by omega)
    have tail (i : Nat) (hi : i < n) : peer ≠ layout.physical (p + 1 + BitVec.ofNat 64 i) := by
      change peer ≠ layout.physical (p + BitVec.ofNat 64 1 + BitVec.ofNat 64 i)
      rw [address_offset]
      exact apart (1 + i) (by omega)
    simp only [plan, round_patch _ _ _ _ _ _ _ head, end_patch _ _ _ _ _ _ _ head, ih _ _ tail,
      List.map_append]

private theorem same_site {a b : Site} (ha : a ∈ sites) (hb : b ∈ sites) (offset : a.offset = b.offset) :
    a = b := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

private theorem site_address_unique {base : Address} {a b : Site} (ha : a ∈ sites) (hb : b ∈ sites)
    (address : base + BitVec.ofNat 64 a.offset = base + BitVec.ofNat 64 b.offset) : a = b := by
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp address)
  have fitsA : a.offset + 2 ≤ 16 := (geometry ha).2.1
  have fitsB : b.offset + 2 ≤ 16 := (geometry hb).2.1
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a.offset < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b.offset < 2 ^ 64 by omega)] at same
  exact same_site ha hb same

theorem Retires.unique {base continuation : Address} {s t u : Machine} {left right : List Access}
    (first : Retires base continuation s left t) (other : Retires base continuation s right u)
    (endFirst : t.regs.get? .PC = some continuation) (endOther : u.regs.get? .PC = some continuation) :
    t = u ∧ left = right := by
  induction first generalizing right u with
  | done =>
    cases other with
    | done => exact ⟨rfl, rfl⟩
    | next _ _ _ internal _ _ _ _ _ => exact False.elim (internal endFirst)
  | next first member pc internal _ _ retired _ _ ih =>
    cases other with
    | done => exact False.elim (internal endOther)
    | next other here pc' _ _ _ retired' _ rest =>
      have same := site_address_unique member here (Option.some.inj (pc.symm.trans pc'))
      cases same
      have mid := retired.symm.trans retired'
      cases mid
      obtain ⟨finish, events⟩ := ih rest endFirst endOther
      exact ⟨finish, congrArg (List.cons _) events⟩

private theorem next_unique {base continuation : Address} {s t u : Machine} {site : Site} {event : Access}
    (member : site ∈ sites) (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
    (retired : (retireDecoded site.encoding.width site.instr).run s = .ok true t)
    (one : Retires base continuation s [event] u) : t = u := by
  cases one with
  | next chosen member' pc' _ _ _ retired' _ rest =>
    cases rest with
    | done =>
      have eq := site_address_unique member member' (Option.some.inj (pc.symm.trans pc'))
      cases eq
      have next := retired.symm.trans retired'
      cases next
      rfl

theorem StatePath.last {base continuation : Address} {s t : Machine} {trace : List Access}
    {states : List Machine} (path : StatePath base continuation s trace states t) : states.getLastD s = t := by
  induction path with
  | done => rfl
  | next _ _ ih => rw [List.getLastD_cons]; exact ih

theorem StatePath.patch_suffix {base continuation peer : Address} {byte : BitVec 8}
    {s middle t : Machine} {before after : List Access} {states : List Machine}
    (prefixRun : Retires base continuation s before middle)
    (original : StatePath base continuation s (before ++ after) states t)
    (patched : StatePath base continuation (patchRAM s peer byte) (before ++ after)
      (states.map fun m => patchRAM m peer byte) (patchRAM t peer byte)) :
    Retires base continuation (patchRAM middle peer byte) after (patchRAM t peer byte) := by
  induction prefixRun generalizing states with
  | done => exact patched.erase
  | next site member pc _ _ _ retired _ _ ih =>
    cases original with
    | next one tail =>
      cases patched with
      | next _ patchedTail =>
        have identical := next_unique member pc retired one
        cases identical
        exact ih tail patchedTail

end Discv5.Zero.RISCV64
