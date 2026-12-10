import Requirements.Discv5SessionPutARM64Policy
import Models.Discv5SetEndpointARM64Boundary
namespace Discv5.SessionPut.ExpectedARM64
open Arm64 Discv5.Baseline Discv5.SessionPut.ARM64

def scanSlot (table : Address) (i : Nat) : Address := table + BitVec.ofNat 64 (112*i)

def DataRegion (base : Address) (s : State) (p : Address) : Prop :=
  Discv5.Copy.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 p ∨
  Discv5.SessionFind.ARM64.ReadRegion (findEntryProxy base s) p ∨
  (Discv5.SessionFind.ARM64.stack (findEntryProxy base s)).Contains p ∨
  (Discv5.Copy.ARM64.Within (s.readReg64 .x1) 32 p ∨ Discv5.Copy.ARM64.Within (selectedAtEntry s) 32 p) ∨
  (Discv5.Copy.ARM64.Within (s.readReg64 .x2) 32 p ∨ Discv5.Copy.ARM64.Within (selectedAtEntry s+32#64) 32 p) ∨
  (Discv5.Copy.ARM64.Within (s.readReg64 .x0+8#64) 8 p ∨ ∃ j < 256, Discv5.Copy.ARM64.Within (scanSlot (Discv5.SessionFind.ARM64.table s) j+64#64) 8 p) ∨
  (Discv5.Copy.ARM64.Within (s.readReg64 .x3) 16 p ∨ Discv5.Copy.ARM64.Within (s.readReg64 .x4) 16 p ∨
   Discv5.Copy.ARM64.Within (s.readReg64 .x0+24#64) 8 p ∨ Discv5.Copy.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 p ∨
   Discv5.Copy.ARM64.Within (selectedAtEntry s) 112 p)

def Protected (base : Address) (s : State) (p : Address) : Prop :=
  DataRegion base s p ∨ (∃ i : Site, ∃ j < 4, p = sitePC base i+BitVec.ofNat 64 j) ∨
  Discv5.SessionFind.ARM64.CodeRegion (findEntryProxy base s) p ∨
  Discv5.Copy.ARM64.Within (sitePC base (38 : Site)+(-7112#64)) 48 p

def WriteRegion (base : Address) (s : State) (p : Address) : Prop :=
  Discv5.Copy.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 p ∨
  (Discv5.SessionFind.ARM64.stack (findEntryProxy base s)).Contains p ∨
  Discv5.Copy.ARM64.Within (selectedAtEntry s) 112 p


def Completed (base stop : Address) (s t : State) (events : List Access) : Prop :=
  Replay base stop s events t ∧ t.pc = stop

/-- Permissions of the actual state immediately before an instruction retires. -/
def RetirementGranted (s : State) (i : Instr) : Prop :=
  Discv5.SetEndpoint.ARM64.supportedInstruction i = true ∧
  s.mem.canExec s.pc 4 = true ∧
  (∀ width size signed rt mode, i = .ldr width size signed rt mode →
    s.mem.canRead (evalAddrMode s mode).1 size.bytes = true) ∧
  (∀ size rt mode, i = .str size rt mode →
    s.mem.canWrite (evalAddrMode s mode).1 size.bytes = true) ∧
  (∀ rt1 rt2 mode, i = .ldp .W64 false rt1 rt2 mode →
    s.mem.canRead (evalAddrMode s mode).1 8 = true ∧
    s.mem.canRead ((evalAddrMode s mode).1+8#64) 8 = true) ∧
  (∀ rt1 rt2 mode, i = .stp .W64 rt1 rt2 mode →
    s.mem.canWrite (evalAddrMode s mode).1 8 = true ∧
    s.mem.canWrite ((evalAddrMode s mode).1+8#64) 8 = true)

def requirements : Requirements where
  image := arm64Image Discv5.SessionPut.Image.arm64Words
  reference := ∀ base stop s t events, EntryPolicy base stop s → Completed base stop s t events → SlotEffect s t
  abi := ∀ base stop s t events, EntryPolicy base stop s → Completed base stop s t events → t.status = .Running ∧ t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18) ∧ ABI s t
  memorySafety := ∀ base stop s t events, EntryPolicy base stop s → Completed base stop s t events →
    Frame s t ∧ (∀ e ∈ events,
      (∀ j < 4, Protected base s (e.pc+BitVec.ofNat 64 j)) ∧
      (∀ p w, (e.read = some (p,w) ∨ e.write = some (p,w)) → ∀ i < w, DataRegion base s (p+BitVec.ofNat 64 i)) ∧
      (∀ p w, e.write = some (p,w) → ∀ i < w, WriteRegion base s (p+BitVec.ofNat 64 i))) ∧
    (∀ u prior i, Replay base stop s prior u → u.pc ≠ stop →
      (program base).fetchMem u.mem u.pc = some i → RetirementGranted u i) ∧
    ∀ u prior, Replay base stop s prior u →
      192 ≤ s.sp.toNat ∧ s.sp.toNat - 192 ≤ u.sp.toNat ∧ u.sp.toNat ≤ s.sp.toNat
  termination := ∀ base stop s, EntryPolicy base stop s → ∃ t events,
    Completed base stop s t events ∧ events.length ≤ 123269 ∧
    (∀ u xs, Replay base stop s xs u → xs.length ≤ 123269) ∧
    (∀ u xs, Replay base stop s xs u → xs.length < events.length →
      ∃ i, u.status = .Running ∧ u.pc ≠ stop ∧ (program base).fetchMem u.mem u.pc = some i)
  concurrency := ∀ base stop s t events, EntryPolicy base stop s → Completed base stop s t events →
    ∀ peer, ¬Protected base s peer → ∀ u prior, Replay base stop s prior u → ∀ byte : BitVec 8,
      Replay base stop (Discv5.SetEndpoint.ARM64.patch u peer byte) (events.drop prior.length)
        (Discv5.SetEndpoint.ARM64.patch t peer byte)
  publicTrace := ∀ base stop a b, EntryPolicy base stop a → EntryPolicy base stop b → PublicInputs a b →
    ∀ ua ub xs ys, Replay base stop a xs ua → Replay base stop b ys ub → xs.length = ys.length → xs = ys
  disclosure := ∀ base stop a b ta tb xs ys, EntryPolicy base stop a → EntryPolicy base stop b → PublicInputs a b →
    Completed base stop a ta xs → Completed base stop b tb ys →
      xs = ys ∧ ta.readReg64 .x0 = tb.readReg64 .x0 ∧ Frame a ta ∧ Frame b tb
  timing := ∀ (charge : Access → Nat) base stop a b ta tb xs ys,
    EntryPolicy base stop a → EntryPolicy base stop b → PublicInputs a b →
    Completed base stop a ta xs → Completed base stop b tb ys →
    (xs.map charge).sum = (ys.map charge).sum
  effects := ∀ base stop s t events, EntryPolicy base stop s → Completed base stop s t events →
    SlotEffect s t ∧ ABI s t ∧ Frame s t ∧
    (t.vregs,t.tpidrEl0,t.fpsr,t.brk,t.fs,t.oracleIdx,t.exclFails,t.trace) =
      (s.vregs,s.tpidrEl0,s.fpsr,s.brk,s.fs,s.oracleIdx,s.exclFails,s.trace)

end Discv5.SessionPut.ExpectedARM64
