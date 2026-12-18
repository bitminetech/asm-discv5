import ImportedProofs.Discv5HandleMessage.RISCV64Begin

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}

open Discv5.Bucket.RISCV64 (OrdinaryWordWrite patchWord word_regs)

theorem stored_kept (p : Placement) (base : Word) (i : SiteIndex) (s : Machine) (addr value : Word) :
    Kept s (storedWord p base i s addr value) := by
  unfold storedWord
  apply kept_put _ _ _ rfl
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  intro r h
  rw [word_regs]
  exact (kept_put (.refl s) .nextPC _ rfl).registers r h

theorem stored_reg (p : Placement) (base : Word) (i : SiteIndex) (s : Machine) (addr value : Word)
    (r : Register) (h : r ≠ .PC) (g : r ≠ .nextPC) :
    (storedWord p base i s addr value).regs.get? r = s.regs.get? r := by
  unfold storedWord
  rw [read_put_other _ _ _ _ h,word_regs,read_put_other _ _ _ _ g]

def fillTrace (base dst : Address) :=
  bodyLengthTrace base dst ++ capacityTrace base ++ bodyCapacityTrace base dst ++
    offsetValueTrace base ++ bodyOffsetTrace base dst ++ copyBodyArgsTrace base

def fillState (p : Placement) (base dst n src count : Address) (s : Machine) :=
  let t := bodyLengthState p base dst n s
  let u := bodyCapacityState p base dst 1304 (capacityState base t)
  let v := bodyOffsetState p base dst 24 (offsetValueState base u)
  copyBodyArgsState base dst src count v

def RegionReady (p : Placement) (s : Machine) (base stop : Address) :=
  ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop

def CanStore (p : Placement) (s : Machine) (base : Address) (i : SiteIndex) (q : Address) :=
  OrdinaryWordWrite (put s .nextPC (fallPC base i)) q (p.physical q) ∧ q.toNat % 8 = 0

structure FillGrants (p : Placement) (base stop dst n : Address) (s : Machine) : Prop where
  initial : RegionReady p s base stop
  length : CanStore p s base 28 (dst+16#64)
  afterLength : RegionReady p (bodyLengthState p base dst n s) base stop
  capacity : CanStore p (capacityState base (bodyLengthState p base dst n s)) base 30 (dst+0#64)
  afterCapacity : RegionReady p
    (bodyCapacityState p base dst 1304 (capacityState base (bodyLengthState p base dst n s))) base stop
  offset : CanStore p (offsetValueState base
    (bodyCapacityState p base dst 1304 (capacityState base (bodyLengthState p base dst n s)))) base 32 (dst+8#64)
  afterOffset : RegionReady p (bodyOffsetState p base dst 24 (offsetValueState base
    (bodyCapacityState p base dst 1304 (capacityState base (bodyLengthState p base dst n s))))) base stop

theorem fill_run {dst n src count : Address} (g : FillGrants p base stop dst n s)
    (pc : s.regs.get? .PC = some (sitePC base 28))
    (target : s.regs.get? .x19 = some dst) (length : s.regs.get? .x5 = some n)
    (source : s.regs.get? .x9 = some src) (size : s.regs.get? .x18 = some count) :
    let t := fillState p base dst n src count s
    BodyReplay base stop s (fillTrace base dst) t ∧ Kept s t ∧
      t.regs.get? .PC = some (sitePC base 36) := by
  let t := bodyLengthState p base dst n s
  have a := bodyLength_run g.initial pc target length g.length.1 g.length.2
  have pct : t.regs.get? .PC = some (sitePC base 29) := by
    rw [← show fallPC base 28 = sitePC base 29 from pc_add _ _ _ _ rfl]
    exact read_put _ _ _
  obtain ⟨b,kb⟩ := capacity_run g.afterLength pct
  let q := capacityState base t
  have dest : q.regs.get? .x19 = some dst := by
    simp (disch := decide) only [q,capacityState,t,bodyLengthState,advance_other,stored_reg,target]
  have cap : q.regs.get? .x17 = some 1304 := advance_here _ _ _ _ (by decide)
  have c := bodyCapacity_run (s := q) (base := base) (stop := stop) (p := p)
    (fun z k e => g.afterLength z (kb.trans k) e) (read_put _ _ _) dest cap g.capacity.1 g.capacity.2
  let u := bodyCapacityState p base dst 1304 q
  have pcu : u.regs.get? .PC = some (sitePC base 31) := by
    rw [← show fallPC base 30 = sitePC base 31 from pc_add _ _ _ _ rfl]
    exact read_put _ _ _
  obtain ⟨d,kd⟩ := offsetValue_run g.afterCapacity pcu
  let w := offsetValueState base u
  have dw : w.regs.get? .x19 = some dst := by
    simp (disch := decide) only [w,offsetValueState,u,bodyCapacityState,advance_other,stored_reg,dest]
  have off : w.regs.get? .x17 = some 24 := advance_here _ _ _ _ (by decide)
  have e := bodyOffset_run (s := w) (base := base) (stop := stop) (p := p)
    (fun z k eq => g.afterCapacity z (kd.trans k) eq) (read_put _ _ _) dw off g.offset.1 g.offset.2
  let v := bodyOffsetState p base dst 24 w
  have pcv : v.regs.get? .PC = some (sitePC base 33) := by
    rw [← show fallPC base 32 = sitePC base 33 from pc_add _ _ _ _ rfl]
    exact read_put _ _ _
  have dv : v.regs.get? .x19 = some dst := by
    simp (disch := decide) only [v,bodyOffsetState,stored_reg,dw]
  have other (r : Register) (h : r ≠ .PC) (nxt : r ≠ .nextPC) (tmp : r ≠ .x17) :
      v.regs.get? r = s.regs.get? r := by
    simp (disch := assumption) only [v,w,u,q,t,bodyOffsetState,offsetValueState,bodyCapacityState,
      capacityState,bodyLengthState,advance_other,stored_reg]
  obtain ⟨f,kf⟩ := copyBodyArgs_run g.afterOffset pcv dv
    ((other .x9 (by decide) (by decide) (by decide)).trans source)
    ((other .x18 (by decide) (by decide) (by decide)).trans size)
  have kt : Kept s t := stored_kept _ _ _ _ _ _
  have ku : Kept q u := stored_kept _ _ _ _ _ _
  have kv : Kept w v := stored_kept _ _ _ _ _ _
  exact ⟨((((a.append b).append c).append d).append e).append f,
    kt.trans (kb.trans (ku.trans (kd.trans (kv.trans kf)))),read_put _ _ _⟩

theorem fill_args (p : Placement) (base dst n src count : Address) (s : Machine) :
    let t := fillState p base dst n src count s
    t.regs.get? .x10 = some (dst+24) ∧ t.regs.get? .x11 = some (src+1) ∧
    t.regs.get? .x12 = some (count+(-1)) := by
  simp (disch := decide) only [fillState,copyBodyArgsState,advance_other,advance_here,and_self]

end Discv5.HandleMessage.RISCV64
