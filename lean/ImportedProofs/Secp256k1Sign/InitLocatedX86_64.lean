import ImportedProofs.Secp256k1Sign.InitJourneyX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Baseline (Address)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 46000
set_option maxHeartbeats 3500000
attribute [local irreducible] reference nodeId

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel}
    {s t u v : Cpu} {a : Config} {d : Fn} {e : Edge}

def Located (p : LeafPlan f) (s : Cpu) (a : Config) (t : Cpu) : Block → Prop
  | .args .stage => t = s ∧ Launch p s a
  | .args .reseed => After f .hash t ∧ LimitInput (byteView t.mem) f.config f.stage a
  | .args .identity => After f .reseed t ∧ Slice (byteView t.mem) f.config 152 a.byte
  | .checkKey => After f .publicKey t ∧ t.regs.rax = keyStatus a
  | .rejectKey => t.rip = f.base + 57 ∧ t.ms = none ∧ t.regs.get .rsp = f.sp
  | .checkBuild => After f .build t ∧ t.regs.rax = code a
  | .exit => Closing f t (code a) ∧ Result s t (returned t) a
  | b => At f t (offset b)

def Positions (p : LeafPlan f) (s : Cpu) (a : Config) (j : Journey) : List Block → Prop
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
  exact Zeroed.after pos (r.entry pos) h

theorem CopyRun.resume {r : CopyLoan p e s} {len tr}
    (h : CopyRun r len t tr) (pos : At f s (site e)) : After f e t := by
  exact (Copied.after pos (r.entry pos) h).1

theorem Started.key_status {xs} (h : Started p s u v a xs) :
    v.regs.rax = keyStatus a := by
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

end Discv5.Init.X86_64
