import ImportedProofs.Secp256k1Sign.StepCapacityFetchX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000


open Crypto.Poly1305.X86_64 (DataGrants)
open Discv5.RecordBuild.Change (covers)

variable {l : LinkLayout} {base : Word} {s t : Cpu} {P exec : Word → Prop}
  {initial : Cpu} {b : Stream} {p n total visits : Nat}
variable {A : Crypto.Baseline.Authority}

def opened (s : Cpu) := execute prepare s
def testedScratch (s : Cpu) := execute scratchTest (opened s)
def scanning (s : Cpu) := execute rangeCode (testedScratch s)

structure Begin (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (s : Cpu) : Prop where
  pc : s.rip = base
  live : s.ms = none
  code : Installed l A.executable base s
  sep : ∀ p, A.executable p → ¬A.writable p
  save : DataGrants A prepare s
  scratch : DataGrants A scratchTest (opened s)
  bad : canonical (base+710) = true

theorem Begin.fetch (h : Begin l A base s) :
    (∃ tr, Replay A s (prepare ++ scratchTest) tr (testedScratch s)) ∧
    (testedScratch s).rip = base + (if scratchSize (opened s) < 65536 then 710 else 48) ∧
    (testedScratch s).regs = (opened s).regs ∧ (testedScratch s).ms = none ∧
    Installed l A.executable base (testedScratch s) := by
  have m : Matches l startSites := start_decoded l
  have init : Fragment l base s prepare :=
    .atOffset 0 prepare (m.slice 0 _ _ rfl) (by decide +kernel) (by simpa using h.pc)
  have f := open_frame s h.live
  obtain ⟨⟨_,save⟩,image⟩ := (init f.live).replay h.code h.sep h.save
  have ip : (opened s).rip = base+34 := f.pc.trans (by rw [h.pc])
  obtain ⟨branch,regs,_,on,_⟩ := scratch_effect _ base ip f.live h.bad
  have test := Fragment.atOffset (base := base) 34 scratchTest (m.slice 13 _ _ rfl) (by decide +kernel) ip
  obtain ⟨⟨_,run⟩,out⟩ := (test on).replay image h.sep h.scratch
  exact ⟨⟨_,save.append run⟩,branch,regs,on,out⟩

theorem Begin.short (h : Begin l A base s) (small : (scratchSize (opened s)).toNat < 65536)
    (n capacity : Nat) :
    CapacityExit (testedScratch s) base (preflight (scratchSize (opened s)).toNat b n capacity) := by
  obtain ⟨_,ip,regs,_⟩ := h.fetch
  rw [if_pos (show scratchSize (opened s) < 65536 from small)] at ip
  rw [preflight,if_pos small]
  exact ⟨ip,by rw [regs]; exact (open_frame s h.live).short⟩

structure StreamStart (b : Stream) (s : Cpu) (n : Nat) : Prop where
  length : (count s).toNat = n
  ordered : (start s).toNat + n < 2^64
  aligned : (start s).toNat % 8 = 0
  contents : EventBytes s.mem.read (start s) b 0 n
  apart : ∀ i < n, ∀ j < 8, start s + BitVec.ofNat 64 i ≠ s.regs.rsp + BitVec.ofNat 64 j ∧
    start s + BitVec.ofNat 64 i ≠ s.regs.rsp + 8 + BitVec.ofNat 64 j

theorem Begin.ready (h : Begin l A base s) (space : 65536 ≤ (scratchSize (opened s)).toNat)
    (data : DataGrants A rangeCode (testedScratch s)) (a : StreamStart b (testedScratch s) total) :
    (∃ tr, Replay A (testedScratch s) rangeCode tr (scanning s)) ∧
    inScan base b (scanning s) 0 total ∧ counter (scanning s) = 0 ∧
    Installed l A.executable base (scanning s) := by
  obtain ⟨_,ip,_,live,code⟩ := h.fetch
  rw [if_neg (show ¬scratchSize (opened s) < 65536 from Nat.not_lt.mpr space)] at ip
  have m : Matches l startSites := start_decoded l
  have range := range_effect _ live
  have path := Fragment.atOffset (base := base) 48 rangeCode (m.slice 15 _ _ rfl) (by decide +kernel) ip
  obtain ⟨run,out⟩ := (path range.live).replay code h.sep data
  obtain ⟨stopEq,countEq,pos⟩ := range.slots
  refine ⟨run,⟨?_,?_⟩,?_,out⟩
  · rw [scanning,range.pc,ip,BitVec.add_assoc]; rfl
  · rw [scanning,position,pos,stopEq,countEq,range.memory]
    apply Pending.start
    refine ⟨by rw [stop,BitVec.toNat_add,a.length,Nat.mod_eq_of_lt a.ordered],a.aligned,?_⟩
    intro i hi
    unfold RecordBuild.Change.window locals
    refine Eq.trans (Discv5.Bucket.X86_64.writeN_outside _ _ _ 0 8
      (fun j hj => (a.apart i hi j hj).2)) ?_
    exact (Discv5.Bucket.X86_64.writeN_outside _ _ _ (stop (testedScratch s)) 8
      (fun j hj => (a.apart i hi j hj).1)).trans (a.contents i hi)
  · rw [counter,scanning,countEq]; rfl

end Discv5.Step.X86_64
