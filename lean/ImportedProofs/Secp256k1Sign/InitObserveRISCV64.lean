import ImportedProofs.Secp256k1Sign.InitLimitEventsRISCV64
import ImportedProofs.Secp256k1Sign.InitMemoryEventsRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary wrapperObservations scalarTrace scalar_observations)
open Discv5.Reseed.RISCV64 (fetchGranules)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxHeartbeats 6500000
set_option maxRecDepth 46000

def events (l : LinkLayout) (a : Config) (s : CPU) (r : Block) :=
  match r with
  | .call e => fetchGranules s.pc (callSite l e).encoding.width
  | _ => wrapperObservations s (block l (cap4 a) (cap6 a) r)

def observedBlock (l : LinkLayout) (j : Journey) (a : Config) (r : Block) := events l a (j r) r

variable {f : Frame} {p : LeafPlan f} {s t u v : CPU} {a b : Config}

theorem Located.call_events {e : Edge} (h : Located p s a u (.call e)) :
    events p.link a u (.call e) = fetches p.link e f.base := by
  simp only [Located] at h
  rw [events,h.pc,fetches,location]
  rfl

theorem Located.same {r : Block} (h : Located p s a u r) (k : Located p t b v r)
    (valid : r ≠ .rejectKey) : u.pc = v.pc ∧ requirements u v r := by
  cases r with
  | args e =>
    cases e <;> simp only [Located,requirements,and_true] at h k ⊢
    case stage =>
      obtain ⟨rfl,left⟩ := h
      obtain ⟨rfl,right⟩ := k
      have shared := left.matchFrame.trans right.matchFrame.symm
      have sp : u.reg 2 - 2272 = v.reg 2 - 2272 := congrArg Frame.sp shared
      exact ⟨congrArg Frame.base shared,by bv_omega⟩
    case identity => exact ⟨h.1.pc.trans k.1.pc.symm,h.1.config.trans k.1.config.symm,h.1.stage.trans k.1.stage.symm⟩
    case reseed => exact h.1.pc.trans k.1.pc.symm
    all_goals exact h.pc.trans k.pc.symm
  | rejectKey => contradiction
  | exit => exact ⟨h.1.pc.trans k.1.pc.symm,h.1.stack.trans k.1.stack.symm⟩
  | checkKey | checkBuild => exact ⟨h.1.pc.trans k.1.pc.symm,trivial⟩
  | call | ok =>
    simp only [Located] at h k
    exact ⟨h.pc.trans k.pc.symm,trivial⟩

theorem Located.local_events {r : Block} (h : Located p s a u r) (k : Located p t b v r)
    (pub : Public a b) : events p.link a u r = events p.link b v r := by
  by_cases skip : r = .rejectKey
  · subst r; rfl
  obtain ⟨pc,req⟩ := h.same k skip
  by_cases limitsOnly : r = .args .reseed
  · subst r
    simp only [Located] at h k
    obtain ⟨x,m⟩ := h
    obtain ⟨y,n⟩ := k
    rw [← x.config,← x.stage] at m
    rw [← y.config,← y.stage] at n
    simp only [events,block]
    rw [limits_events u _ m,limits_events v _ n,
      copy_public pc (x.config.trans y.config.symm) (x.stage.trans y.stage.symm),
      x.pc,y.pc,x.config,y.config,x.stage,y.stage,(caps_public pub).1,(caps_public pub).2]
  cases r with
  | call e => rw [h.call_events,k.call_events]
  | _ =>
    simp only [events]
    rw [Init.RISCV64.local_events _ _ _ _ u rfl limitsOnly,
      Init.RISCV64.local_events _ _ _ _ v rfl limitsOnly]
    exact scalar_public _ pc req

end Discv5.Init.RISCV64
