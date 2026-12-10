import Requirements.Discv5SessionPutARM64View
import Requirements.Discv5CopyARM64
import Models.Discv5BucketARM64

/-! Caller-entry resource policy for the ARM64 cache adapter. The definitions
are kept in the expected side and contain no proof-module dependencies. -/
namespace Discv5.SessionPut.ExpectedARM64
open Arm64 Discv5.Baseline Discv5.SessionPut.ARM64

def selectedAtEntry (s : State) : Address :=
  Discv5.SessionFind.ARM64.table s + BitVec.ofNat 64 (112 * Discv5.SessionPut.selected (Discv5.SessionFind.ARM64.slotData s) (Discv5.SessionFind.ARM64.request s) (Discv5.SessionFind.ARM64.endpointBytes s))

def findEntryProxy (base : Address) (s : State) : State :=
  { ((s.writeReg64 .lr (sitePC base (15 : Site)+4#64)).setPC (sitePC base (15 : Site)+(-236#64))) with
    sp := (Discv5.Bucket.ARM64.stack s).base }

structure CopyAccess (s : State) (pc ret stack dst src : Address) : Prop where
  loaded : Discv5.Copy.ARM64.ImageLoaded pc s.mem
  running : s.status = .Running
  returnSeparate : ¬ Discv5.Copy.ARM64.Within pc 48 ret
  writable : s.mem.canWrite dst 32 = true
  readable : s.mem.canRead src 32 = true
  codeSeparate : ∀ a, Discv5.Copy.ARM64.Within pc 48 a → ¬ Discv5.Copy.ARM64.Within dst 32 a
  buffersSeparate : ∀ a, Discv5.Copy.ARM64.Within src 32 a → ¬ Discv5.Copy.ARM64.Within dst 32 a
  codeValid : Region.Valid ⟨pc,48⟩
  sourceValid : Region.Valid ⟨src,32⟩
  outputValid : Region.Valid ⟨dst,32⟩
  stackAligned : stack.toNat % 16 = 0
  returnAligned : ret.toNat % 4 = 0
  returnExecutable : s.mem.canExec ret 4 = true

structure CopyFramePolicy (pc ret dst src : Address) (untouched : Address → Prop) : Prop where
  source : ∀ i < 32, untouched (src+BitVec.ofNat 64 i)
  destination : ∀ i < 32, untouched (dst+BitVec.ofNat 64 i)
  returnCode : ∀ i < 4, untouched (ret+BitVec.ofNat 64 i)
  code : ∀ (i : Fin 12) j, j < 4 → untouched (pc+BitVec.ofNat 64 (4*i.val)+BitVec.ofNat 64 j)

structure FindSafety (base : Address) (s : State) : Prop where
  caller : ∀ (i : Discv5.SessionFind.ARM64.Site) j, j < 4 →
    ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (Discv5.SessionFind.ARM64.sitePC (findEntryProxy base s).pc i+BitVec.ofNat 64 j)
  callee : ∀ i, i < Discv5.Model.ByteEqual.Image.arm64Words.length → ∀ j < 4,
    ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (Discv5.SessionFind.ARM64.target (findEntryProxy base s).pc+BitVec.ofNat 64 (4*i)+BitVec.ofNat 64 j)
  put : ∀ (i : Site) (j : Nat), j < 4 →
    ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base s)).Contains (sitePC base i + BitVec.ofNat 64 j)

structure InputSafety (base : Address) (s : State) : Prop where
  id : ∀ i < 32, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (s.readReg64 .x1+BitVec.ofNat 64 i) ∧ ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base s)).Contains (s.readReg64 .x1+BitVec.ofNat 64 i)
  endpoint : ∀ i < 32, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (s.readReg64 .x2+BitVec.ofNat 64 i) ∧ ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base s)).Contains (s.readReg64 .x2+BitVec.ofNat 64 i)
  writeKey : ∀ i < 16, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (s.readReg64 .x3+BitVec.ofNat 64 i) ∧ ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base s)).Contains (s.readReg64 .x3+BitVec.ofNat 64 i) ∧ ¬Discv5.Copy.ARM64.Within (selectedAtEntry s) 64 (s.readReg64 .x3+BitVec.ofNat 64 i)
  readKey : ∀ i < 16, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (s.readReg64 .x4+BitVec.ofNat 64 i) ∧ ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base s)).Contains (s.readReg64 .x4+BitVec.ofNat 64 i) ∧ ¬Discv5.Copy.ARM64.Within (selectedAtEntry s) 64 (s.readReg64 .x4+BitVec.ofNat 64 i)
  clock : ∀ i < 8, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (s.readReg64 .x0+24#64+BitVec.ofNat 64 i) ∧ ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base s)).Contains (s.readReg64 .x0+24#64+BitVec.ofNat 64 i) ∧ ¬Discv5.Copy.ARM64.Within (selectedAtEntry s) 64 (s.readReg64 .x0+24#64+BitVec.ofNat 64 i)
  keyWrites : ∀ j < 2, ∀ k < 8, ∀ off ∈ [72,80], ¬Discv5.Zero.ARM64.Within (selectedAtEntry s+BitVec.ofNat 64 off) 8 (s.readReg64 .x4+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 k)
  clockWrites : ∀ k < 8, ∀ off ∈ [72,80,88,96,104], ¬Discv5.Zero.ARM64.Within (selectedAtEntry s+BitVec.ofNat 64 off) 8 (s.readReg64 .x0+24#64+BitVec.ofNat 64 k)

structure ABISafety (base : Address) (s : State) : Prop where
  lookup : ∀ j < 12, ∀ k < 8, ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base s)).Contains ((Discv5.Bucket.ARM64.stack s).base+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 k)
  copies : ∀ j < 12, ∀ k < 8, ¬Discv5.Copy.ARM64.Within (selectedAtEntry s) 64 ((Discv5.Bucket.ARM64.stack s).base+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 k)
  stores : ∀ j < 12, ∀ k < 8, ∀ off ∈ [64,72,80,88,96,104], ¬Discv5.Zero.ARM64.Within (selectedAtEntry s+BitVec.ofNat 64 off) 8 ((Discv5.Bucket.ARM64.stack s).base+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 k)

structure WriteSafety (base : Address) (s : State) (slot : Address) (untouched : Address → Prop) : Prop where
  code : ∀ (i : Site) (j : Nat), j < 4 → untouched (sitePC base i + BitVec.ofNat 64 j)
  rd0 : ∀ i < 8, untouched (s.readReg64 .x3+BitVec.ofNat 64 i)
  rd1 : ∀ i < 8, untouched (s.readReg64 .x3+8#64+BitVec.ofNat 64 i)
  rd2 : ∀ i < 8, untouched (s.readReg64 .x4+BitVec.ofNat 64 i)
  rd3 : ∀ i < 8, untouched (s.readReg64 .x4+8#64+BitVec.ofNat 64 i)
  writes : ∀ off ∈ [64,72,80,88,96,104], ∀ i < 8, untouched (slot+BitVec.ofNat 64 off+BitVec.ofNat 64 i)
  clock : ∀ i < 8, untouched (s.readReg64 .x0+24#64+BitVec.ofNat 64 i)
  saved : ∀ j < 12, ∀ i < 8, untouched ((Discv5.Bucket.ARM64.stack s).base+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 i)

structure WriteAccess (base stop : Address) (s : State) (slot : Address) : Prop where
  loaded : ImageLoaded base s.mem
  stops : ∀ i : Site, 43 ≤ i.val → i.val ≤ 59 → sitePC base i ≠ stop
  codeStack : ∀ (i : Site) (j : Nat), j < 4 → ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (sitePC base i + BitVec.ofNat 64 j)
  rd0 : s.mem.canRead (s.readReg64 .x3) 8 = true
  rd1 : s.mem.canRead (s.readReg64 .x3+8#64) 8 = true
  rd2 : s.mem.canRead (s.readReg64 .x4) 8 = true
  rd3 : s.mem.canRead (s.readReg64 .x4+8#64) 8 = true
  wr0 : s.mem.canWrite (slot+72#64) 8 = true
  wr1 : s.mem.canWrite (slot+72#64+8#64) 8 = true
  wr2 : s.mem.canWrite (slot+88#64) 8 = true
  wr3 : s.mem.canWrite (slot+88#64+8#64) 8 = true
  counter : s.mem.canWrite (slot+104#64) 8 = true
  clock : s.mem.canRead (s.readReg64 .x0+24#64) 8 = true
  marker : s.mem.canWrite (slot+64#64) 8 = true
  separate : ∀ (i : Site) (j : Nat), j < 4 → ∀ off ∈ [64,72,80,88,96,104],
      ¬Discv5.Zero.ARM64.Within (slot+BitVec.ofNat 64 off) 8 (sitePC base i + BitVec.ofNat 64 j)
  aligned : (Discv5.Bucket.ARM64.stack s).base.toNat % 16 = 0
  saved : ∀ j < 12, s.mem.canRead ((Discv5.Bucket.ARM64.stack s).base+BitVec.ofNat 64 (8*j)) 8 = true

structure EntryPolicy (base stop : Address) (s : State) : Prop where
  loaded : ImageLoaded base s.mem
  running : s.status = .Running
  pc : s.pc = sitePC base (0 : Site)
  stops : ∀ i : Site, i.val ≤ 41 → sitePC base i ≠ stop
  stop42 : sitePC base (42 : Site) ≠ stop
  findStopOriginal : ¬Discv5.SessionFind.ARM64.CodeRegion (findEntryProxy base s) stop
  copyStop : ¬Discv5.Copy.ARM64.Within (sitePC base (38 : Site)+(-7112#64)) 48 stop
  copyStop2 : ¬Discv5.Copy.ARM64.Within (sitePC base (42 : Site)+(-7128#64)) 48 stop
  lower : 96 ≤ s.sp.toNat
  aligned : s.sp.toNat % 16 = 0
  separate : ∀ (i : Site) (j : Nat), j < 4 →
      ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (sitePC base i + BitVec.ofNat 64 j)
  writable : ∀ k < 12, s.mem.canWrite ((Discv5.Bucket.ARM64.stack s).base + BitVec.ofNat 64 (8*k)) 8 = true
  findEntry : Discv5.SessionFind.ARM64.Entry (findEntryProxy base s)
  firstAccess : CopyAccess s (sitePC base (38 : Site)+(-7112#64)) (sitePC base (38 : Site)+4#64) (Discv5.Bucket.ARM64.stack s).base (selectedAtEntry s) (s.readReg64 .x1)
  secondAccess : CopyAccess s (sitePC base (42 : Site)+(-7128#64)) (sitePC base (42 : Site)+4#64) (Discv5.Bucket.ARM64.stack s).base (selectedAtEntry s+32#64) (s.readReg64 .x2)
  writeAccess : WriteAccess base stop s (selectedAtEntry s)
  findSafety : FindSafety base s
  firstFramePolicy : CopyFramePolicy (sitePC base (38 : Site)+(-7112#64)) (sitePC base (38 : Site)+4#64) (selectedAtEntry s) (s.readReg64 .x1)
      (fun a => ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 a ∧ ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base s)).Contains a)
  secondFramePolicy : CopyFramePolicy (sitePC base (42 : Site)+(-7128#64)) (sitePC base (42 : Site)+4#64) (selectedAtEntry s+32#64) (s.readReg64 .x2)
      (fun a => ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 a ∧ ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base s)).Contains a ∧ ¬Discv5.Copy.ARM64.Within (selectedAtEntry s) 32 a)
  sourceApartOriginal : ∀ i < 32, ¬Discv5.Copy.ARM64.Within (selectedAtEntry s) 32 (s.readReg64 .x2+BitVec.ofNat 64 i)
  putApartOriginal : ∀ (i : Site) (j : Nat), j < 4 → ¬Discv5.Copy.ARM64.Within (selectedAtEntry s) 32 (sitePC base i + BitVec.ofNat 64 j)
  abiSafety : ABISafety base s
  inputSafety : InputSafety base s
  writeSafety : WriteSafety base s (selectedAtEntry s) (fun a => ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base s)).Contains a ∧ ¬Discv5.Copy.ARM64.Within (selectedAtEntry s) 64 a)
  apart : ∀ a, (∃ i < 8, a = s.readReg64 .x0+8#64+BitVec.ofNat 64 i) ∨
      (∃ k < 256, ∃ i < 8, a = Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table s) k + 64#64 + BitVec.ofNat 64 i) ∨
      (∃ k < 256, ∃ i < 32, a = Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table s) k + 0#64 + BitVec.ofNat 64 i) ∨
      (∃ k < 256, ∃ i < 32, a = Discv5.SessionFind.ARM64.slotAddress (Discv5.SessionFind.ARM64.table s) k + 32#64 + BitVec.ofNat 64 i) ∨
      (∃ i < 32, a = s.readReg64 .x1+BitVec.ofNat 64 i) ∨
      (∃ i < 32, a = s.readReg64 .x2+BitVec.ofNat 64 i) →
      ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 a
  returnStop : s.readReg64 .lr = stop

end Discv5.SessionPut.ExpectedARM64
