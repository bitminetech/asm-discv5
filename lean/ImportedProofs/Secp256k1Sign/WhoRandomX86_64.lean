import ImportedProofs.Secp256k1Sign.WhoRandom
import ImportedProofs.Discv5SendMessage.X86_64Draw

namespace Discv5.OnWhoareyou.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open Discv5.SendMessage (Generator)
open Discv5.Random.X86_64

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable {i : Input} {s : Cpu}

theorem invoke_draw {base sha d authority} {held : Address → Prop} {site : Sample}
    (generator : Generator (byteView s.mem) i.layout i.send (site.before i))
    (state : s.regs.get .rdi = i.layout.state)
    (dest : output s = site.region i)
    (entry : Entry base sha d s authority) :
    ∃ t events, Completed base sha d authority s t events ∧
      site.Effect i held (Reseed.X86_64.privateStack s) (byteView s.mem) (byteView t.mem) ∧ (ABI s t) := by
  have term := X86_64.discv5_random.equal.termination
  simp only [Random.X86_64.requirements] at term
  obtain ⟨t,events,run,abi⟩ := term.1 _ _ _ _ _ entry
  have pair := SendMessage.X86_64.random_result generator state entry run
  rw [dest] at pair
  have keep := (X86_64.discv5_random.equal.memorySafety _ _ _ _ _ _ _ entry run).1
  have pos : countState s = i.layout.cursor := by
    unfold countState
    rw [state]
    rfl
  refine ⟨t,events,run,⟨pair.1,pair.2,?_⟩,abi⟩
  intro q h away
  have outside : ¬(Reseed.X86_64.privateStack s).Contains q := fun b => away (.inl b)
  have count : ¬(countState s).Contains q := by rw [pos]; exact fun b => away (.inr (.inl b))
  have buffer : ¬(output s).Contains q := by rw [dest]; exact fun b => away (.inr (.inr b))
  exact keep q outside count buffer

theorem draw_trace {j : Input} {site : Sample} {t u v : Cpu} {base sha d p q x y}
    (pub : SearchPublic i j) (la : s.regs.get .rdi = i.layout.state) (rb : t.regs.get .rdi = j.layout.state)
    (left : output s = site.region i) (right : output t = site.region j)
    (stack : s.regs.get .rsp = t.regs.get .rsp)
    (back : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp))
    (a : Entry base sha d s p) (b : Entry base sha d t q)
    (first : Completed base sha d p s u x) (second : Completed base sha d q t v y) : x = y := by
  have dest := left.trans ((site.region_eq pub).trans right.symm)
  have same : PublicInputs s t :=
    ⟨la.trans (pub.state.trans rb.symm),congrArg Crypto.Baseline.Region.base dest,
      BitVec.eq_of_toNat_eq (congrArg Crypto.Baseline.Region.bytes dest),stack,back⟩
  exact (X86_64.discv5_random.equal.publicTrace _ _ _ _ _ _ _ _ _ _ _ a b same first second).1

end Discv5.OnWhoareyou.X86_64
