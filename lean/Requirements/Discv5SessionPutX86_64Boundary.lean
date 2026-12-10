import Requirements.Discv5SessionPutX86_64Policy

/-! Explicit original-entry grants for the linked execution. -/
namespace Discv5.SessionPut.ExpectedX86_64
open X86 Discv5.Baseline Discv5.SessionPut.X86_64

def equalTarget (base : Address) : Address := Discv5.SessionFind.X86_64.target (findTarget base)

def Images (base : Address) (s : Cpu) : Prop :=
  ImageLoaded base s.mem ∧
  Discv5.SessionFind.X86_64.ImageLoaded (findTarget base) s.mem ∧
  Discv5.Model.ByteEqual.X86_64.ImageLoaded (equalTarget base) s.mem ∧
  Discv5.Copy.X86_64.ImageLoaded (copyTarget base) s.mem

def ImageByte (base q : Address) : Prop :=
  (∃ i < Image.x86_64.length, q = base + BitVec.ofNat 64 i) ∨
  (∃ i < Discv5.SessionFind.Image.x86_64.length, q = findTarget base + BitVec.ofNat 64 i) ∨
  (∃ i < Discv5.Model.ByteEqual.Image.x86_64Bytes.length, q = equalTarget base + BitVec.ofNat 64 i) ∨
  (∃ i < Discv5.Copy.Image.x86_64.length, q = copyTarget base + BitVec.ofNat 64 i)

def ImagesSeparate (s : Cpu) : Prop :=
  ∀ q, ImageByte s.rip q →
    ¬(Discv5.SessionPut.ExpectedX86_64.privateStack s).Contains q ∧
    ¬(Discv5.SessionPut.ExpectedX86_64.outputSlot s).Contains q

def writeKeyLoan (s : Cpu) : Region := ⟨s.regs.rcx, 16⟩
def readKeyLoan (s : Cpu) : Region := ⟨s.regs.r8, 16⟩
def clockLoan (s : Cpu) : Region := ⟨s.regs.rdi + 24#64, 8⟩

def ReadRegion (s : Cpu) (q : Address) : Prop :=
  Discv5.SessionFind.X86_64.ReadRegion (findInput s) q ∨
  (Region.mk (s.regs.rsp - 128#64) 136).Contains q ∨ (writeKeyLoan s).Contains q ∨
  (readKeyLoan s).Contains q ∨ (clockLoan s).Contains q

structure EntryPolicy (authority : Discv5.SessionFind.X86_64.Authority)
    (g1 g2 : Discv5.Copy.X86_64.Grants) (stop : Address) (s : Cpu) : Prop where
  termination : TerminationPolicy authority g1 g2 stop s
  caller : CallerRegions s
  lower : 128 ≤ s.regs.rsp.toNat
  upper : s.regs.rsp.toNat + 8 ≤ 2^64
  writeValid : (writeKeyLoan s).Valid
  readValid : (readKeyLoan s).Valid
  clockValid : (clockLoan s).Valid
  images : Images s.rip s
  separate : ImagesSeparate s
  clear : s.flags.df = false
  executable : ∀ q, ImageByte s.rip q → authority.exec q
  readable : ∀ q, ReadRegion s q → authority.read q
  writable : ∀ q, (privateStack s).Contains q ∨ (outputSlot s).Contains q → authority.write q


def Completed (stop : Address) (s t : Cpu) (trace : List Access) : Prop :=
  Replay s.rip stop s trace t ∧ t.rip = stop

def Granted (authority : Discv5.SessionFind.X86_64.Authority) (s : Cpu) (e : Access) : Prop :=
  (∀ j < e.length, ImageByte s.rip (e.pc + BitVec.ofNat 64 j) ∧ authority.exec (e.pc + BitVec.ofNat 64 j)) ∧
  (∀ p n, e.read = some (p,n) → ∀ j < n,
    ReadRegion s (p + BitVec.ofNat 64 j) ∧ authority.read (p + BitVec.ofNat 64 j)) ∧
  (∀ p n, e.write = some (p,n) → ∀ j < n,
    ((privateStack s).Contains (p + BitVec.ofNat 64 j) ∨ (outputSlot s).Contains (p + BitVec.ofNat 64 j)) ∧
      authority.write (p + BitVec.ofNat 64 j))

def Protected (s : Cpu) (p : Address) : Prop :=
  ImageByte s.rip p ∨ ReadRegion s p ∨ (privateStack s).Contains p ∨ (outputSlot s).Contains p

def Patched (s t : Cpu) (p : Address) (v : BitVec 8) : Prop :=
  t = {s with mem := t.mem} ∧ ∀ q, t.mem.read q = (s.mem.write p v).read q

def requirements : Requirements where
  image := Image.x86_64
  reference := ∀ a g h stop s t events, EntryPolicy a g h stop s → Completed stop s t events → SlotEffect s t
  abi := ∀ a g h stop s t events, EntryPolicy a g h stop s → Completed stop s t events → ABI s t ∧ t.ms = none
  memorySafety := ∀ a g h stop s t events, EntryPolicy a g h stop s → Completed stop s t events →
    Frame s t ∧ (∀ e ∈ events, Granted a s e) ∧
    ∀ u before, Replay s.rip stop s before u → u.rip ≠ stop →
      s.regs.rsp.toNat - 128 ≤ u.regs.rsp.toNat ∧ u.regs.rsp.toNat ≤ s.regs.rsp.toNat
  termination := ∀ a g h stop s, EntryPolicy a g h stop s → ∃ t events,
    Completed stop s t events ∧ events.length ≤ 157585 ∧
    (∀ u before, Replay s.rip stop s before u → before.length ≤ 157585) ∧
    (∀ u before, Replay s.rip stop s before u → before.length < events.length →
      ∃ i, u.ms = none ∧ u.rip ≠ stop ∧ fetch s.rip u = some i)
  concurrency := ∀ a g h stop s t events, EntryPolicy a g h stop s → Completed stop s t events →
    ∀ peer, ¬Protected s peer → ∀ u before, Replay s.rip stop s before u → ∀ byte : BitVec 8,
      ∃ output, Replay s.rip stop {u with mem := u.mem.write peer byte} (events.drop before.length) output ∧
        Patched t output peer byte
  publicTrace := ∀ a b g1 g2 h1 h2 sa sb s u,
    EntryPolicy a g1 g2 sa s → EntryPolicy b h1 h2 sb u → PublicInputs s u →
    ∀ x y xs ys, Replay s.rip sa s xs x → Replay u.rip sb u ys y → xs.length = ys.length → xs = ys
  disclosure := ∀ a b g1 g2 h1 h2 sa sb s u x y xs ys,
    EntryPolicy a g1 g2 sa s → EntryPolicy b h1 h2 sb u → PublicInputs s u →
    Completed sa s x xs → Completed sb u y ys → xs = ys ∧ x.regs.rax = y.regs.rax ∧ Frame s x ∧ Frame u y
  timing := ∀ (charge : Access → Nat) a b g1 g2 h1 h2 sa sb s u x y xs ys,
    EntryPolicy a g1 g2 sa s → EntryPolicy b h1 h2 sb u → PublicInputs s u →
    Completed sa s x xs → Completed sb u y ys → (xs.map charge).sum = (ys.map charge).sum
  effects := ∀ a g h stop s t events, EntryPolicy a g h stop s → Completed stop s t events →
    SlotEffect s t ∧ ABI s t ∧ Frame s t ∧
    (t.xmm,t.mmx,t.mxcsr,t.fsBase,t.gsBase,t.flags.df,t.oracle.bits) =
      (s.xmm,s.mmx,s.mxcsr,s.fsBase,s.gsBase,s.flags.df,s.oracle.bits)

end Discv5.SessionPut.ExpectedX86_64
