import Proofs.Discv5SessionPutX86_64Ambient
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

def Classified (i : Instr) : Prop :=
  i ∈ instructions ∨ i ∈ Discv5.SessionFind.X86_64.instructions ∨
  i ∈ Discv5.Model.ByteEqual.X86_64.instructions ∨ i ∈ Discv5.Copy.X86_64.instructions

theorem own_decode_member {off : Nat} {i : Instr} (member : off ∈ offsets)
    (decoded : decode (Image.x86_64.drop off) = some i) : i ∈ instructions := by
  have mapped : some i ∈ instructions.map some := by
    rw [← decoded_image]
    exact List.mem_map.mpr ⟨off, member, decoded⟩
  simpa only [List.mem_map, Option.some.injEq, exists_eq_right] using mapped

theorem fetched_classified {base : Address} {s : Cpu} {i : Instr}
    (own : ImageLoaded base s.mem)
    (find : Discv5.SessionFind.X86_64.ImageLoaded (findTarget base) s.mem)
    (equal : Discv5.Model.ByteEqual.X86_64.ImageLoaded (equalTarget base) s.mem)
    (fetched : fetch base s = some i) : Classified i := by
  unfold fetch at fetched
  dsimp only at fetched
  split at fetched
  next inside =>
    split at fetched
    next member =>
      rw [own] at fetched
      exact Or.inl (own_decode_member member fetched)
    next => contradiction
  next outside =>
    split at fetched
    next copyInside => exact Or.inr (Or.inr (Or.inr (copy_fetch_member fetched)))
    next copyOutside =>
      unfold Discv5.SessionFind.X86_64.fetch at fetched
      dsimp only at fetched
      split at fetched
      next findInside =>
        split at fetched
        next member =>
          rw [find] at fetched
          exact Or.inr (Or.inl (find_decode_member member fetched))
        next => contradiction
      next findOutside =>
        obtain ⟨site, here⟩ := equal_fetch_site fetched
        have actual := Discv5.Model.ByteEqual.X86_64.fetch_instruction equal site here
        have same : i = Discv5.Model.ByteEqual.X86_64.instructions[site.val]! :=
          Option.some.inj (fetched.symm.trans actual)
        subst i
        apply Or.inr; apply Or.inr; apply Or.inl
        rw [getElem!_pos Discv5.Model.ByteEqual.X86_64.instructions site.val site.isLt]
        exact List.getElem_mem site.isLt

theorem classified_step_ambient (s : Cpu) (i : Instr) (live : s.ms = none)
    (clear : s.flags.df = false) (classified : Classified i) : Ambient (step i s) = Ambient s := by
  rcases classified with own | find | equal | copy
  · exact ordinary_ambient s i ((List.all_eq_true.mp own_instructions_ordinary) i own)
  · exact ordinary_ambient s i ((List.all_eq_true.mp find_instructions_ordinary) i find)
  · exact ordinary_ambient s i ((List.all_eq_true.mp equal_instructions_ordinary) i equal)
  · exact copy_member_ambient s i live clear copy

inductive ClassifiedReplay (base stop : Address) : Cpu → List Access → Cpu → Prop where
  | done (s : Cpu) : ClassifiedReplay base stop s [] s
  | next {s t : Cpu} {i : Instr} {xs : List Access}
      (live : s.ms = none) (inside : s.rip ≠ stop) (fetched : fetch base s = some i)
      (classified : Classified i) (rest : ClassifiedReplay base stop (step i s) xs t) :
      ClassifiedReplay base stop s (observe s i :: xs) t

theorem ClassifiedReplay.ambient {base stop : Address} {s t : Cpu} {events : List Access}
    (run : ClassifiedReplay base stop s events t) (clear : s.flags.df = false) :
    Ambient t = Ambient s := by
  induction run with
  | done => rfl
  | @next u v i tail live away fetched classification rest ih =>
    have same := classified_step_ambient u i live clear classification
    have nextClear : (step i u).flags.df = false := by
      have eq := congrArg (fun x => x.2.2.2.2.2.1) same
      exact eq.trans clear
    exact (ih nextClear).trans same

end Discv5.SessionPut.X86_64
