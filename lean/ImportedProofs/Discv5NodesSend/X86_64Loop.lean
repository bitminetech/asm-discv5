import ImportedProofs.Discv5NodesSend.X86_64Body

namespace Discv5.NodesSend.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

variable {c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))} {k : Nat} {rec : Record} {d : Round}


def Processed (auth : MsgFinish.X86_64.Authority) (l : Layout) (r : Request) (initial : Cpu) (k : Nat) (d : Round) : Prop :=
  d.branch = (selectTrace initial.rip) ∧ ∃ fit : k < r.records.length, ∃ s u w,
    CopiedAt auth l r initial k r.records[k] d s u w

structure Walked (auth : MsgFinish.X86_64.Authority) (l : Layout) (r : Request) (initial : Cpu)
    (e : Opening) (ds : List Round) : Prop where
  opened : ∃ u w b, OpenedAt auth l r initial e u w b
  bound : ds.length ≤ r.records.length
  parts : ∀ j (fit : j < ds.length), Processed auth l r initial j ds[j]

namespace Interface
variable (h : Interface auth r c initial)
include h

theorem advance (reach : Reached initial k s) (cur : Here l r code initial k (assembled r k) 21 s)
    (fit : k < r.records.length) :
    ∃ d t, Cycle initial s d t ∧ d.steps ≤ 2200 := by
  have o := h.origin
  obtain ⟨testedPath,atGate⟩ := cur.select o
  rw [advance_target o fit] at atGate
  have there : Selected r initial k (tested initial.rip (index r k) r.hi s) := ⟨_,reach,rfl⟩
  obtain ⟨d,t,run,branch,b⟩ := h.iterate there atGate fit rfl
  refine ⟨d,t,⟨(cur.test o fit.le).2 fit,(tested initial.rip (index r k) r.hi s),?_⟩,b⟩
  obtain ⟨u,v,w,z,body⟩ := run
  refine ⟨u,v,w,z,?_,?_,body⟩
  · rw [branch]; exact testedPath
  · rw [branch]; rfl

theorem cycle (reach : Reached initial k s) (cur : Here l r code initial k (assembled r k) 21 s)
    (bound : k ≤ r.records.length) (step : Cycle initial s d t) :
    k < r.records.length ∧ Here l r code initial (k+1) (assembled r (k+1)) 21 t ∧ Processed auth l r initial k d := by
  obtain ⟨more,y,b,u,z,w,seg,len,body⟩ := step
  have o := h.origin
  have fit := (cur.test o bound).1 more
  obtain ⟨testedPath,atGate⟩ := cur.select o
  obtain ⟨rfl,obs⟩ := seg.segment_unique testedPath len
  rw [advance_target o fit] at atGate
  have there : Selected r initial k (tested initial.rip (index r k) r.hi s) := ⟨_,reach,rfl⟩
  obtain ⟨inv,u',w',facts⟩ := h.iteration there atGate fit rfl (d := d) (t := t) ⟨b,u,z,w,body⟩
  exact ⟨fit,inv,obs,fit,_,u',w',facts⟩

theorem walked {e ds} (run : Walk initial e ds s) :
    Here l r code initial ds.length (assembled r ds.length) 21 s ∧ Walked auth l r initial e ds := by
  induction run with
  | start opened =>
    obtain ⟨inv,facts⟩ := h.opened opened
    exact ⟨inv,facts,Nat.zero_le _,by simp⟩
  | @step ds s d t path step ih =>
    obtain ⟨fit,next,part⟩ := h.cycle ⟨_,_,path,rfl⟩ ih.1 ih.2.bound step
    refine ⟨?_,ih.2.opened,?_,?_⟩
    · simpa only [List.length_append,List.length_singleton] using next
    · simpa only [List.length_append,List.length_singleton] using fit
    · intro j hj
      by_cases lt : j < ds.length
      · rw [List.getElem_append_left lt]
        exact ih.2.parts j lt
      · simp only [List.length_append,List.length_singleton] at hj
        have : j = ds.length := by omega
        subst j
        simp only [List.getElem_append_right (Nat.le_refl ds.length),Nat.sub_self,List.getElem_cons_zero]
        exact part

theorem walk (bound : k ≤ r.records.length) :
    ∃ e ds s, Walk initial e ds s ∧ ds.length = k ∧
      e.steps ≤ 400 ∧ (ds.map Round.steps).sum ≤ k * 2200 := by
  induction k with
  | zero =>
    obtain ⟨e,s,opened,cost⟩ := h.opening
    exact ⟨e,[],s,.start opened,rfl,cost,by simp⟩
  | succ k ih =>
    obtain ⟨e,ds,s,path,len,first,rest⟩ := ih (by omega)
    have inv := (h.walked path).1
    rw [len] at inv
    obtain ⟨d,t,more,cost⟩ := h.advance ⟨_,_,path,len⟩ inv bound
    refine ⟨e,ds ++ [d],t,.step path more,by simp [len],first,?_⟩
    simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil]
    omega

end Interface
end Discv5.NodesSend.X86_64
