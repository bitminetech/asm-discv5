import ImportedProofs.Secp256k1Sign.InitJourneyRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open Discv5.Baseline (Address)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 46000
set_option maxHeartbeats 3500000
attribute [local irreducible] reference nodeId

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel}
    {s t u v : CPU} {a : Config} {d : Fn} {e : Edge}

def Located (p : LeafPlan f) (s : CPU) (a : Config) (t : CPU) : Block → Prop
  | .args .stage => t = s ∧ Launch p s a
  | .args .reseed => After f .hash t ∧ LimitInput t.mem f.config f.stage a
  | .args .identity => After f .reseed t ∧ Slice t.mem f.config 152 a.byte
  | .checkKey => After f .publicKey t ∧ t.reg 10 = keyStatus a
  | .rejectKey => True
  | .checkBuild => After f .build t ∧ t.reg 10 = code a
  | .exit => Closing f t (code a) ∧ Result s t (returned t) a
  | b => At f t (offset b)

def Positions (p : LeafPlan f) (s : CPU) (a : Config) (j : Journey) : List Block → Prop
  | [] => True
  | b :: rest => Located p s a (j b) b ∧ Positions p s a j rest

theorem Positions.get {j : Journey} {bs : List Block} (h : Positions p s a j bs)
    {b : Block} (member : b ∈ bs) : Located p s a (j b) b := by
  induction bs with
  | nil => contradiction
  | cons k bs ih =>
    rw [Positions] at h
    rcases List.mem_cons.mp member with rfl | next
    · exact h.1
    · exact ih h.2 next

theorem ZeroRun.resume {r : ZeroLoan p e s} {len tr}
    (h : ZeroRun r len t tr) (pos : At f s (site e)) : After f e t := by
  obtain ⟨_,done,_,rfl⟩ := h
  exact (done.after pos r.view (r.entry pos)).2

theorem CopyRun.resume {r : CopyLoan p e s} {len tr}
    (h : CopyRun r len t tr) (pos : At f s (site e)) : After f e t := by
  obtain ⟨_,done,_,rfl⟩ := h
  exact (done.after pos r.view (r.entry pos)).2.1

theorem Started.key_status {xs} (h : Started p s u v a xs) :
    v.reg 10 = keyStatus a := by
  have result := h.result.result
  unfold KeyCall.Outcome at result
  unfold keyStatus
  cases eq : a.scalar <;> rw [eq] at result
  · exact result
  · exact result.1

theorem Started.located {xs} (h : Started p s u v a xs) :
    Positions p s a (openingAt s u v) opening := by
  obtain ⟨r,zero⟩ := h.stage
  have pos := h.launch.stage.sitePC
  exact ⟨⟨rfl,h.launch⟩,pos,zero.resume pos,h.site.sitePC,⟨h.result.pos,h.key_status⟩,trivial⟩

end Discv5.Init.RISCV64
