import Requirements.Discv5SessionPutX86_64Proxies

/-! Caller-entry resource conditions for the cache update. -/
namespace Discv5.SessionPut.ExpectedX86_64
open X86 Discv5.Baseline Discv5.SessionPut.X86_64

structure LoopCode (base stop : Address) : Prop where
  away : ∀ i : Site, sitePC base i ≠ stop
  executable : ∀ i : Site, canonical (sitePC base i) = true

def SpillApart (s : Cpu) (q : Address) : Prop :=
  ∀ k < 8, ∀ j < 8, q ≠ spillAddress s (k + 1) + BitVec.ofNat 64 j

def FindUntouched (s : Cpu) (q : Address) : Prop :=
  SpillApart s q ∧ ¬(Discv5.SessionFind.X86_64.stack (findInput s)).Contains q

structure StagePolicy (authority : Discv5.SessionFind.X86_64.Authority)
    (firstGrants secondGrants : Discv5.Copy.X86_64.Grants) (stop : Address) (s : Cpu) : Prop where
  live : s.ms = none
  loaded : ImageLoaded s.rip s.mem
  pushApart : ∀ k < 6, ∀ j < 8, ∀ i < Image.x86_64.length,
    s.rip + BitVec.ofNat 64 i ≠ spillAddress s (k + 1) + BitVec.ofNat 64 j
  code : LoopCode s.rip stop
  findCanonical : canonical (findTarget s.rip) = true
  findEntry : Discv5.SessionFind.X86_64.Entry authority (findInput s)
  findStop : ¬Discv5.SessionFind.X86_64.CodeRegion (findInput s) stop
  codeApart : ∀ i < Image.x86_64.length, FindUntouched s (s.rip + BitVec.ofNat 64 i)
  ctx : ∀ i < 8, FindUntouched s (Discv5.SessionFind.X86_64.context s + BitVec.ofNat 64 i)
  id : ∀ i < 32, SpillApart s (Discv5.SessionFind.X86_64.needle s + BitVec.ofNat 64 i)
  endpoint : ∀ i < 32, SpillApart s (Discv5.SessionFind.X86_64.endpoint s + BitVec.ofNat 64 i)
  slots : ∀ j < 256, ∀ i < 72, FindUntouched s
    (Discv5.SessionFind.X86_64.slotAddress (Discv5.SessionFind.X86_64.table s) j + BitVec.ofNat 64 i)
  tableNonzero : 0 < (Discv5.SessionFind.X86_64.table s).toNat
  tableValid : (Discv5.SessionFind.X86_64.table s).toNat + 256 * 112 ≤ 2^64
  copyCanonical : canonical (copyTarget s.rip) = true
  firstEntry : Discv5.Copy.X86_64.Entry firstGrants
    (firstCopyInput s.rip (selectionProxy s.rip s (Discv5.SessionPut.ExpectedX86_64.selectedAddress s)))
  secondEntry : Discv5.Copy.X86_64.Entry secondGrants
    (secondCopyInput s.rip (selectionProxy s.rip s (Discv5.SessionPut.ExpectedX86_64.selectedAddress s)))
  copyOutside : ¬(Discv5.Copy.X86_64.code
    (firstCopyInput s.rip (selectionProxy s.rip s (Discv5.SessionPut.ExpectedX86_64.selectedAddress s)))).Contains stop
  parentFirstOutside : ∀ i < Image.x86_64.length,
    ¬(Discv5.Copy.X86_64.destination
      (firstCopyInput s.rip (selectionProxy s.rip s (Discv5.SessionPut.ExpectedX86_64.selectedAddress s)))).Contains
      (s.rip + BitVec.ofNat 64 i)
  parentSecondOutside : ∀ i < Image.x86_64.length,
    ¬(Discv5.Copy.X86_64.destination
      (secondCopyInput s.rip (selectionProxy s.rip s (Discv5.SessionPut.ExpectedX86_64.selectedAddress s)))).Contains
      (s.rip + BitVec.ofNat 64 i)
  parentCallApart : ∀ i < Image.x86_64.length, ∀ j < 8,
    s.rip + BitVec.ofNat 64 i ≠ (findInput s).regs.rsp + BitVec.ofNat 64 j
  copyFirstOutside : ∀ i < Discv5.Copy.Image.x86_64.length,
    ¬(Discv5.Copy.X86_64.destination
      (firstCopyInput s.rip (selectionProxy s.rip s (Discv5.SessionPut.ExpectedX86_64.selectedAddress s)))).Contains
      (copyTarget s.rip + BitVec.ofNat 64 i)
  copyStackOutside : ∀ i < Discv5.Copy.Image.x86_64.length,
    ¬(Discv5.SessionFind.X86_64.stack (findInput s)).Contains (copyTarget s.rip + BitVec.ofNat 64 i)
  copyCallApart : ∀ i < Discv5.Copy.Image.x86_64.length, ∀ j < 8,
    copyTarget s.rip + BitVec.ofNat 64 i ≠ (findInput s).regs.rsp + BitVec.ofNat 64 j

def tailSP (s : Cpu) : Address := (findInput s).regs.rsp + 8#64
def firstSlot (s : Cpu) : Region := ⟨Discv5.SessionPut.ExpectedX86_64.selectedAddress s, 32⟩
def secondSlot (s : Cpu) : Region := ⟨Discv5.SessionPut.ExpectedX86_64.selectedAddress s + 32#64, 32⟩

structure TerminationPolicy (authority : Discv5.SessionFind.X86_64.Authority)
    (g1 g2 : Discv5.Copy.X86_64.Grants) (stop : Address) (s : Cpu) : Prop where
  stage : StagePolicy authority g1 g2 stop s
  tailCode : ∀ off ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64],
    ∀ n < Image.x86_64.length, ∀ m < 8,
    s.rip + BitVec.ofNat 64 n ≠
      Discv5.SessionPut.ExpectedX86_64.selectedAddress s + off + BitVec.ofNat 64 m
  tailStack : ∀ k < 64, ∀ off ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64], ∀ j < 8,
    tailSP s + BitVec.ofNat 64 k ≠
      Discv5.SessionPut.ExpectedX86_64.selectedAddress s + off + BitVec.ofNat 64 j
  stackLoan : ∀ k < 64,
    ¬(Discv5.SessionFind.X86_64.stack (findInput s)).Contains (tailSP s + BitVec.ofNat 64 k)
  stackCall : ∀ k < 64, ∀ j < 8,
    tailSP s + BitVec.ofNat 64 k ≠ (findInput s).regs.rsp + BitVec.ofNat 64 j
  stackFirst : ∀ k < 64, ¬(firstSlot s).Contains (tailSP s + BitVec.ofNat 64 k)
  stackSecond : ∀ k < 64, ¬(secondSlot s).Contains (tailSP s + BitVec.ofNat 64 k)
  returnCanonical : canonical ((findInput s).mem.readSize .q (tailSP s + 56#64)) = true
  returnStop : (findInput s).mem.readSize .q (tailSP s + 56#64) = stop

structure CallerRegions (s : Cpu) : Prop where
  stackOutput : (privateStack s).Disjoint (outputSlot s)
  idStack : ∀ i < 32, ¬(privateStack s).Contains (s.regs.rsi + BitVec.ofNat 64 i)
  endpointStack : ∀ i < 32, ¬(privateStack s).Contains (s.regs.rdx + BitVec.ofNat 64 i)
  endpointSlot : ∀ i < 32, ¬(outputSlot s).Contains (s.regs.rdx + BitVec.ofNat 64 i)
  clockStack : ∀ i < 8, ¬(privateStack s).Contains (s.regs.rdi + 24#64 + BitVec.ofNat 64 i)
  clockSlot : ∀ i < 8, ¬(outputSlot s).Contains (s.regs.rdi + 24#64 + BitVec.ofNat 64 i)
  keyStack : ∀ src ∈ [s.regs.rcx, s.regs.rcx + 8#64, s.regs.r8, s.regs.r8 + 8#64],
    ∀ i < 8, ¬(privateStack s).Contains (src + BitVec.ofNat 64 i)
  keySlot : ∀ src ∈ [s.regs.rcx, s.regs.rcx + 8#64, s.regs.r8, s.regs.r8 + 8#64],
    ∀ i < 8, ¬(outputSlot s).Contains (src + BitVec.ofNat 64 i)

end Discv5.SessionPut.ExpectedX86_64
