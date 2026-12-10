import Std.Tactic.BVDecide
import Proofs.Discv5ByteEqualX86_64
import Proofs.Discv5SessionPutX86_64Observers
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8000

theorem find_decoded_image :
    Discv5.SessionFind.X86_64.offsets.map
      (fun off => Discv5.SessionFind.X86_64.decode (Discv5.SessionFind.Image.x86_64.drop off)) =
      Discv5.SessionFind.X86_64.instructions.map some := by
  decide +kernel

theorem find_decode_member {off : Nat} {i : Instr}
    (member : off ∈ Discv5.SessionFind.X86_64.offsets)
    (decoded : Discv5.SessionFind.X86_64.decode (Discv5.SessionFind.Image.x86_64.drop off) = some i) :
    i ∈ Discv5.SessionFind.X86_64.instructions := by
  have mapped : some i ∈ Discv5.SessionFind.X86_64.instructions.map some := by
    rw [← find_decoded_image]
    exact List.mem_map.mpr ⟨off, member, decoded⟩
  simpa only [List.mem_map, Option.some.injEq, exists_eq_right] using mapped


private theorem displaced_difference (base u v o : BitVec 64) :
    (base + u + o) - (base + v) = o + (u - v) := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  calc
    base + u + o = o + ((u - v + v) + base) := by
      rw [BitVec.sub_add_cancel]
      ac_rfl
    _ = o + (u - v) + (base + v) := by ac_rfl

theorem find_local_fetch_agrees {base : Address} {s : Cpu} {i : Instr}
    (inside : (s.rip - findTarget base).toNat < Discv5.SessionFind.Image.x86_64.length)
    (fetched : Discv5.SessionFind.X86_64.fetch (findTarget base) s = some i) :
    fetch base s = some i := by
  have off : (s.rip - findTarget base).toNat ∈ Discv5.SessionFind.X86_64.offsets := by
    unfold Discv5.SessionFind.X86_64.fetch at fetched
    dsimp only at fetched
    rw [if_pos inside] at fetched
    split at fetched
    · assumption
    · contradiction
  have out : ¬(s.rip - base).toNat < Image.x86_64.length := by
    simp only [Discv5.SessionFind.X86_64.offsets, List.mem_cons, List.not_mem_nil, or_false] at off
    rcases off with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      have hb := congrArg (BitVec.ofNat 64) h
      simp only [BitVec.ofNat_toNat] at hb
      have hp := congrArg (findTarget base + ·) hb
      simp only [BitVec.setWidth_eq, BitVec.add_comm (findTarget base), BitVec.sub_add_cancel] at hp
      rw [hp]
      change ¬(((_ + (base - 128#64)) - base).toNat < 198)
      clear fetched h hb hp s i inside
      have cancel (x : BitVec 64) : x + (base - 128#64) - base = x - 128#64 := by
        have rearr : x + (base - 128#64) = (x - 128#64) + base := by
          simp only [BitVec.sub_eq_add_neg, ← BitVec.add_assoc, BitVec.add_comm base (-128#64)]
        rw [rearr, BitVec.add_sub_cancel]
      rw [cancel]
      decide
  have copyOut : ¬(s.rip - copyTarget base).toNat < Discv5.Copy.Image.x86_64.length := by
    simp only [Discv5.SessionFind.X86_64.offsets, List.mem_cons, List.not_mem_nil, or_false] at off
    rcases off with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      have hb := congrArg (BitVec.ofNat 64) h
      simp only [BitVec.ofNat_toNat] at hb
      have hp := congrArg (findTarget base + ·) hb
      simp only [BitVec.setWidth_eq, BitVec.add_comm (findTarget base), BitVec.sub_add_cancel] at hp
      rw [hp]
      change ¬(((_ + (base - 128#64)) - (base - 6960#64)).toNat < 9)
      clear fetched h hb hp s i inside out
      have cancel (x : BitVec 64) : x + (base - 128#64) - (base - 6960#64) = x + 6832#64 := by
        rw [BitVec.add_comm x, BitVec.sub_eq_add_neg base 128#64,
          BitVec.sub_eq_add_neg base 6960#64, displaced_difference]
        rfl
      rw [cancel]
      decide
  unfold fetch
  dsimp only
  rw [if_neg out, if_neg copyOut]
  exact fetched


theorem find_local_observer_agrees {base : Address} {s : Cpu} {i : Instr}
    (loaded : Discv5.SessionFind.X86_64.ImageLoaded (findTarget base) s.mem)
    (inside : (s.rip - findTarget base).toNat < Discv5.SessionFind.Image.x86_64.length)
    (fetched : Discv5.SessionFind.X86_64.fetch (findTarget base) s = some i) :
    observe s i = Discv5.SessionFind.X86_64.observe s i := by
  unfold Discv5.SessionFind.X86_64.fetch at fetched
  dsimp only at fetched
  rw [if_pos inside] at fetched
  split at fetched
  next member =>
    rw [loaded] at fetched
    exact find_observer_agrees s i (find_decode_member member fetched)
  next => contradiction


def equalTarget (base : Address) : Address := Discv5.SessionFind.X86_64.target (findTarget base)

theorem equal_fetch_site {base : Address} {s : Cpu} {i : Instr}
    (fetched : Discv5.Model.ByteEqual.X86_64.fetch (equalTarget base) s = some i) :
    ∃ site : Fin 14, s.rip = Discv5.Model.ByteEqual.X86_64.sitePC (equalTarget base) site := by
  unfold Discv5.Model.ByteEqual.X86_64.fetch at fetched
  cases h : Discv5.Model.ByteEqual.X86_64.siteAt (s.rip - equalTarget base).toNat with
  | none => rw [h] at fetched; contradiction
  | some site =>
    refine ⟨site, ?_⟩
    have off := List.find?_some h
    simp only [beq_iff_eq] at off
    unfold Discv5.Model.ByteEqual.X86_64.sitePC
    rw [off, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

theorem equal_observer_loaded {base : Address} {s : Cpu} {i : Instr}
    (loaded : Discv5.Model.ByteEqual.X86_64.ImageLoaded (equalTarget base) s.mem)
    (fetched : Discv5.Model.ByteEqual.X86_64.fetch (equalTarget base) s = some i) :
    observe s i = Discv5.SessionFind.X86_64.observe s i := by
  obtain ⟨site, here⟩ := equal_fetch_site fetched
  have actual := Discv5.Model.ByteEqual.X86_64.fetch_instruction loaded site here
  have same : i = Discv5.Model.ByteEqual.X86_64.instructions[site.val]! := Option.some.inj (fetched.symm.trans actual)
  subst i
  apply equal_observer_agrees
  rw [getElem!_pos Discv5.Model.ByteEqual.X86_64.instructions site.val site.isLt]
  exact List.getElem_mem site.isLt



theorem equal_site_regions (base : Address) (site : Fin 14) :
    let pc := Discv5.Model.ByteEqual.X86_64.sitePC (equalTarget base) site
    ¬ (pc - base).toNat < Image.x86_64.length ∧
    ¬ (pc - copyTarget base).toNat < Discv5.Copy.Image.x86_64.length ∧
    ¬ (pc - findTarget base).toNat < Discv5.SessionFind.Image.x86_64.length := by
  have reduced : base - 128#64 - 6800#64 = base + (-6928#64) := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have a (o : Address) : (base - 128#64 - 6800#64 + o) - base = o - 6928#64 := by
    rw [reduced]
    rw [BitVec.sub_eq_add_neg o]
    simpa only [BitVec.add_zero, BitVec.sub_zero] using
      displaced_difference base (-6928#64) 0#64 o
  have b (o : Address) : (base - 128#64 - 6800#64 + o) - (base - 6960#64) = o + 32#64 := by
    rw [reduced, BitVec.sub_eq_add_neg base 6960#64, displaced_difference]
    rfl
  have c (o : Address) : (base - 128#64 - 6800#64 + o) - (base - 128#64) = o - 6800#64 := by
    rw [reduced, BitVec.sub_eq_add_neg base 128#64, displaced_difference]
    rw [BitVec.sub_eq_add_neg o]
    exact congrArg (o + ·) (by decide)
  dsimp only [Discv5.Model.ByteEqual.X86_64.sitePC, equalTarget,
    Discv5.SessionFind.X86_64.target, findTarget, copyTarget]
  rw [a, b, c]
  have cases : site = 0 ∨ site = 1 ∨ site = 2 ∨ site = 3 ∨ site = 4 ∨ site = 5 ∨ site = 6 ∨ site = 7 ∨ site = 8 ∨ site = 9 ∨ site = 10 ∨ site = 11 ∨ site = 12 ∨ site = 13 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide


theorem equal_fetch_agrees {base : Address} {s : Cpu} {i : Instr}
    (fetched : Discv5.Model.ByteEqual.X86_64.fetch (equalTarget base) s = some i) :
    fetch base s = some i ∧ Discv5.SessionFind.X86_64.fetch (findTarget base) s = some i := by
  obtain ⟨site, here⟩ := equal_fetch_site fetched
  have regions := equal_site_regions base site
  change ¬ (_ - base).toNat < Image.x86_64.length ∧
    ¬ (_ - copyTarget base).toNat < Discv5.Copy.Image.x86_64.length ∧
    ¬ (_ - findTarget base).toNat < Discv5.SessionFind.Image.x86_64.length at regions
  rw [← here] at regions
  have child : Discv5.SessionFind.X86_64.fetch (findTarget base) s = some i := by
    unfold Discv5.SessionFind.X86_64.fetch
    dsimp only
    rw [if_neg regions.2.2]
    exact fetched
  constructor
  · unfold fetch
    dsimp only
    rw [if_neg regions.1, if_neg regions.2.1]
    exact child
  · exact child


theorem find_step_agrees {base : Address} {s : Cpu} {i : Instr}
    (callerLoaded : Discv5.SessionFind.X86_64.ImageLoaded (findTarget base) s.mem)
    (equalLoaded : Discv5.Model.ByteEqual.X86_64.ImageLoaded (equalTarget base) s.mem)
    (fetched : Discv5.SessionFind.X86_64.fetch (findTarget base) s = some i) :
    fetch base s = some i ∧ observe s i = Discv5.SessionFind.X86_64.observe s i := by
  by_cases inside : (s.rip - findTarget base).toNat < Discv5.SessionFind.Image.x86_64.length
  · exact ⟨find_local_fetch_agrees inside fetched, find_local_observer_agrees callerLoaded inside fetched⟩
  · have leaf : Discv5.Model.ByteEqual.X86_64.fetch (equalTarget base) s = some i := by
      unfold Discv5.SessionFind.X86_64.fetch at fetched
      dsimp only at fetched
      rw [if_neg inside] at fetched
      exact fetched
    exact ⟨(equal_fetch_agrees leaf).1, equal_observer_loaded equalLoaded leaf⟩


theorem find_replay_append {base stop : Address} {s t u : Cpu} {xs ys : List Access}
    (first : Discv5.SessionFind.X86_64.Replay base stop s xs t)
    (second : Discv5.SessionFind.X86_64.Replay base stop t ys u) :
    Discv5.SessionFind.X86_64.Replay base stop s (xs ++ ys) u := by
  induction first with
  | done => exact second
  | next live away fetched rest ih => exact .next live away fetched (ih second)

theorem find_replay_lift {base stop : Address} {s t : Cpu} {events : List Access}
    (run : Discv5.SessionFind.X86_64.Replay (findTarget base) stop s events t)
    (images : ∀ u xs, Discv5.SessionFind.X86_64.Replay (findTarget base) stop s xs u →
      Discv5.SessionFind.X86_64.ImageLoaded (findTarget base) u.mem ∧
      Discv5.Model.ByteEqual.X86_64.ImageLoaded (equalTarget base) u.mem) :
    Replay base stop s events t := by
  induction run with
  | done => exact .done _
  | @next u v i tail live away fetched rest ih =>
    have loaded := images u [] (.done _)
    have agrees := find_step_agrees loaded.1 loaded.2 fetched
    have restImages : ∀ w xs, Discv5.SessionFind.X86_64.Replay (findTarget base) stop (step i u) xs w →
      Discv5.SessionFind.X86_64.ImageLoaded (findTarget base) w.mem ∧
      Discv5.Model.ByteEqual.X86_64.ImageLoaded (equalTarget base) w.mem := by
      intro w xs pathRun
      apply images w (Discv5.SessionFind.X86_64.observe u i :: xs)
      exact .next live away fetched pathRun
    have lifted := ih restImages
    rw [← agrees.2]
    exact .next live away agrees.1 lifted

end Discv5.SessionPut.X86_64
