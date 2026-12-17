import ImportedProofs.Discv5NodesRecord.RISCV64Front

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view stack Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.RISCV64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.NodeAdd.RISCV64 (endpointPlacement)

variable {l : Layout} {p : Placement} {base : Address} {d : Descriptor l} {s : Machine} {linked : LinkedImage} {t : Machine}
    {e : FrontLoad d p base s linked} {f : FrontLoad d p base t linked}
    {ba bb : List Copy.RISCV64.Access} {ea eb : Trace} {u w : Machine}

open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Bucket.RISCV64 (advanceData pushState allocation patchWord word_regs stack stackPointer)
open Discv5.NodeAdd.RISCV64 (branchState)

private def Agree (r : Register) (s t : Machine) : Prop := s.regs.get? r = t.regs.get? r

private theorem paired_put {r q : Register} {x : RegisterType q}
    (h : r ≠ q → Agree r s t) : Agree r (put s q x) (put t q x) := by
  unfold Agree
  by_cases eq : r = q
  · subst r
    rw [read_put,read_put]
  · rw [read_put_other _ _ _ _ eq,read_put_other _ _ _ _ eq]
    exact h eq

private theorem paired_patch {r : Register} {x y v z : Address} (h : Agree r s t) :
    Agree r (patchWord s x v) (patchWord t y z) := by
  unfold Agree
  rw [word_regs,word_regs]
  exact h

private theorem paired_advance {r q : Register} {x : RegisterType q} {pc : Address}
    (h : r ≠ .PC → r ≠ q → r ≠ .nextPC → Agree r s t) :
    Agree r (advanceData s pc q x) (advanceData t pc q x) :=
  paired_put fun hp => paired_put fun hq => paired_put (h hp hq)

private theorem paired_store {r : Register} {i : SiteIndex} {addr x : Address} (h : Agree r s t) :
    Agree r (storedWord p base i s addr x) (storedWord p base i t addr x) :=
  paired_put fun _ => paired_patch (paired_put fun _ => h)

private theorem paired_save (r : Register) (h : Agree r s t) (sp : stackPointer s = stackPointer t)
    (n : Nat) : Agree r (pushState p s base n) (pushState p t base n) := by
  induction n with
  | zero =>
    simp only [pushState,allocation,stack,sp]
    exact paired_put fun _ => paired_put fun _ => paired_put fun _ => h
  | succ n ih =>
    rw [pushState,pushState]
    exact paired_put fun _ => paired_patch (paired_put fun _ => ih)

private theorem at_copy (a : Front e ba ea u) (b : Front f bb eb w)
    (r : Register) (regs : s.regs.get? r = t.regs.get? r)
    (tmp : r ≠ .x5) : Agree r a.a b.a := by
  obtain ⟨x,mx,hx⟩ := a.copySite.preparation
  obtain ⟨y,my,hy⟩ := b.copySite.preparation
  obtain ⟨i,ci,ix⟩ := mx.shape
  obtain ⟨j,cj,jy⟩ := my.shape
  rw [hx,hy,ix,jy]
  unfold handoff headerState called measured branchState
  apply paired_put; intro hp
  apply paired_put; intro hp
  apply paired_put; intro hp
  apply paired_advance; intro hpc hq hn
  apply paired_advance; intro hpc hq hn
  apply paired_advance; intro hpc hq hn
  apply paired_advance; intro hpc hq hn
  apply paired_advance; intro hpc hq hn
  apply paired_advance; intro hpc hq hn
  apply paired_advance; intro hpc hq hn
  apply paired_advance; intro hpc hq hn
  apply paired_store
  apply paired_advance; intro hpc hq hn
  apply paired_store
  apply paired_advance; intro hpc hq hn
  apply paired_store
  apply paired_advance; intro hpc hq hn
  apply paired_advance; intro hpc hq hn
  apply paired_advance; intro hpc hq hn
  apply paired_put; intro hp
  apply paired_put; intro hp
  apply paired_advance; intro hpc hq hn
  apply paired_advance; intro hpc hq hn
  by_cases ctr : r = .x21
  · subst r
    exact ci.counter.trans cj.counter.symm
  unfold Agree
  rw [ci.rest r hpc hn tmp ctr,cj.rest r hpc hn tmp ctr]
  change Agree r _ _
  unfold tested initialized checked guarded guardCompare guardMoves branchState
  apply paired_put; intro hp
  apply paired_put; intro hp
  apply paired_advance; intro hpc hq hn
  apply paired_advance; intro hpc hq hn
  apply paired_advance; intro hpc hq hn
  apply paired_put; intro hp
  apply paired_put; intro hp
  apply paired_advance; intro hpc hq hn
  apply paired_advance; intro hpc hq hn
  apply paired_advance; intro hpc hq hn
  apply paired_advance; intro hpc hq hn
  apply paired_advance; intro hpc hq hn
  apply paired_advance; intro hpc hq hn
  exact paired_save r regs (e.header.sp.trans f.header.sp.symm) 13

private theorem at_decoder (a : Front e ba ea u) (b : Front f bb eb w)
    (r : Register) (regs : s.regs.get? r = t.regs.get? r) :
    a.lane.start.regs.get? r = b.lane.start.regs.get? r := by
  have abi := RISCV64.discv5_copy.equal.abi
  simp only [Copy.RISCV64.requirements] at abi
  have left := (abi _ _ _ _ _ a.copyEntry a.copied).1
  have right := (abi _ _ _ _ _ b.copyEntry b.copied).1
  rw [a.cpuAt,b.cpuAt,a.activation,b.activation]
  change Agree r _ _
  unfold invoke called
  apply paired_put; intro hp
  apply paired_put; intro hp
  apply paired_put; intro hp
  apply paired_advance; intro hpc hq hn
  apply paired_advance; intro hpc hq hn
  apply paired_advance; intro hpc hq hn
  apply paired_advance; intro hpc hq hn
  apply paired_store
  apply paired_advance; intro hpc hq hn
  apply paired_advance; intro hpc hq hn
  apply paired_advance; intro hpc hq hn
  apply paired_advance; intro hpc hq hn
  apply paired_advance; intro hpc hq hn
  have keep : Copy.RISCV64.WritableRegister r = false := by
    cases r <;> first | rfl | contradiction
  unfold Agree
  rw [left.protectedRegisters _ keep,right.protectedRegisters _ keep]
  exact at_copy a b r regs (by assumption)

private theorem uncast {α β : Type} (h : α = β) {x y : Option α}
    (same : x.map (cast h) = y.map (cast h)) : x = y := by
  cases h
  cases x <;> cases y <;> exact same

theorem decoder_regs (a : Front e ba ea u) (b : Front f bb eb w)
    (regs : ∀ i, Crypto.RISCV64.SailPort.readGpr s i = Crypto.RISCV64.SailPort.readGpr t i) : a.lane.s.regs = b.lane.s.regs := by
  obtain ⟨left⟩ := a.decodeEntry
  obtain ⟨right⟩ := b.decodeEntry
  have same (i : Crypto.RISCV64.Reg) : a.lane.s.reg i = b.lane.s.reg i := by
    apply Option.some.inj
    rw [← left.view.regs.gprs i,← right.view.regs.gprs i]
    have raw := regs i
    unfold Crypto.RISCV64.SailPort.readGpr at raw ⊢
    split
    · rfl
    · rename_i nz
      simp only [if_neg nz] at raw
      exact congrArg _ (at_decoder a b _ (uncast _ raw))
  apply Vector.ext
  intro i hi
  by_cases hz : i = 0
  · subst i
    exact a.zeroSlot.trans b.zeroSlot.symm
  have index : (BitVec.ofNat 5 i).toNat = i := Nat.mod_eq_of_lt hi
  have ne : BitVec.ofNat 5 i ≠ 0 := by
    intro h
    rw [h] at index
    exact hz index.symm
  simpa only [CPU.reg,if_neg ne,index] using same (BitVec.ofNat 5 i)

end Discv5.NodesRecord.RISCV64
