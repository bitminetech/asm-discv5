import ImportedProofs.Discv5SendMessage.X86_64Spill
import ImportedProofs.Discv5SendMessage.Routed
import Proofs.Discv5SendMessageX86_64Route
import Proofs.Discv5SendMessageX86_64FinalCalls

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}

def Routed (s : Cpu) (l : Layout) (i : Input) :=
  PairAt l s.mem (secretPtr l i) (bodyPtr l i)

theorem hit_route (base : Address) (v : l.Valid i) (a : l.isa = .x86_64)
    (sep : CodeSeparate l code) (hit : selected i = some j)
    (slot : s.regs.r12 = (l.slot j).base) (work : s.regs.r15 = l.scratch.base)
    (sp : s.regs.rsp = (spillsArea l).base) :
    let t := matched base s
    Routed t l i ∧ DataSame l (byteView s.mem) (byteView t.mem) ∧
      Preserved l code (byteView s.mem) (byteView t.mem) := by
  obtain ⟨key,msg⟩ := hit_ptrs l hit
  have run := pair_frame (m := s.mem) v a sep (secretPtr l i) (bodyPtr l i)
  have eq : (matched base s).mem =
      spilledPair (spillsArea l).base (secretPtr l i) (bodyPtr l i) s.mem := by
    rw [key,msg,← slot,← sp]
    change spilledPair s.regs.rsp _ (s.regs.r15+5472) s.mem = _
    rw [work]
    rfl
  dsimp only [Routed]
  rw [eq]
  exact run

theorem miss_route (base : Address) (v : l.Valid i) (a : l.isa = .x86_64)
    (sep : CodeSeparate l code) (miss : selected i = none)
    (buf : s.regs.r12 = l.probeData.base) (work : s.regs.r15 = l.scratch.base)
    (sp : s.regs.rsp = (spillsArea l).base) :
    let t := unmatched base s
    Routed t l i ∧ DataSame l (byteView s.mem) (byteView t.mem) ∧
      Preserved l code (byteView s.mem) (byteView t.mem) := by
  obtain ⟨key,msg⟩ := miss_ptrs l miss
  have run := pair_frame (m := s.mem) v a sep (secretPtr l i) (bodyPtr l i)
  have eq : (unmatched base s).mem =
      spilledPair (spillsArea l).base (secretPtr l i) (bodyPtr l i) s.mem := by
    rw [key,msg,← buf,← sp]
    change spilledPair s.regs.rsp (s.regs.r15+13064) s.regs.r12 s.mem = _
    rw [work]
    rfl
  dsimp only [Routed]
  rw [eq]
  exact run

theorem header_pair {m n : Mem} {key msg : Address} (v : l.Valid i) (a : l.isa = .x86_64)
    (pair : PairAt l m key msg)
    (write : HeaderEffect (scope l code).protected (byteView m) (byteView n) l.output.base 1304 0) :
    PairAt l n key msg := by
  have sub := (spills_inside v a).1
  have out := (Layout.output_region v).2.1
  have same := write.frame.agree sub.1 (fun q h => .inr (.inl (sub.2 q h))) (fun q h w =>
    v.stackScratch q ⟨sub.2 q h,out.2 q (header_inside out.1 (by change 24 ≤ 1304; decide) q w)⟩)
  have first := same.first (by change 8 ≤ 16; decide)
  have second := same.word 8 (Nat.le_refl _)
  rw [← byteView_read64,← byteView_read64] at first second
  exact ⟨first.trans pair.first,second.trans pair.second⟩

end Discv5.SendMessage.X86_64
