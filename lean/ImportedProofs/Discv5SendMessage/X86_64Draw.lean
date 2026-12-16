import ImportedProofs.Discv5SendMessage.X86_64Mutate
import ImportedProofs.Discv5SendMessage.RandomArea

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open Discv5.Random.X86_64

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable {l : Layout} {i : Input} {s : Cpu}

theorem invoke_draw {base sha d authority} {code : Address → Prop} {site : DrawSite} {start : Word}
    (v : l.Valid i) (arch : l.isa = .x86_64)
    (generator : Generator (byteView s.mem) l i start)
    (state : s.regs.get .rdi = l.state) (ptr : s.regs.get .rsp = l.childSP)
    (dest : output s = site.region l)
    (entry : Entry base sha d s authority) :
    ∃ t events, Completed base sha d authority s t events ∧
      DrawEffect l i code (byteView s.mem) (byteView t.mem) site start ∧ (ABI s t) := by
  have fits : 664 ≤ l.frame.depth := by simp [Layout.frame,PacketEncode.Frame.depth,arch]
  have term := X86_64.discv5_random.equal.termination
  simp only [Random.X86_64.requirements] at term
  obtain ⟨t,events,run,abi⟩ := term.1 _ _ _ _ _ entry
  have pair := random_result generator state entry run
  rw [dest] at pair
  have keep := (X86_64.discv5_random.equal.memorySafety _ _ _ _ _ _ _ entry run).1
  have pos : countState s = l.cursor := by
    unfold countState
    rw [state]
    rfl
  have sub : Within (Reseed.X86_64.privateStack s) l.frame.stack := by
    unfold Reseed.X86_64.privateStack
    rw [ptr]
    exact draw_stack v fits
  refine ⟨t,events,run,draw_effect v generator pair.2 pair.1 ?_,abi⟩
  intro q h away
  have outside : ¬(Reseed.X86_64.privateStack s).Contains q := fun b => away (.inl (sub.2 q b))
  have count : ¬(countState s).Contains q := by rw [pos]; exact fun b => away (.inr (.inl b))
  have buffer : ¬(output s).Contains q := by rw [dest]; exact fun b => away (.inr (.inr b))
  exact keep q outside count buffer

end Discv5.SendMessage.X86_64
