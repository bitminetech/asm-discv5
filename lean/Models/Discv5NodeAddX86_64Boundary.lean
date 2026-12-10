import Models.Discv5NodeAddX86_64
import Reference.Discv5NodeAddProvenance
import Models.Discv5ENREndpointX86_64
import Models.Discv5ByteEqualX86_64
import Models.Discv5NodeFindX86_64
import Models.Discv5IPFitsX86_64
import Models.Discv5BucketX86_64
import Models.Discv5NodeCountX86_64
import Models.Discv5ZeroX86_64
import Models.Discv5CopyX86_64

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline

def scratchBase (s : Cpu) : Val := s.regs.rdi
def enrBase (s : Cpu) : Val := s.regs.rsi
def recordBase (s : Cpu) : Val := s.regs.rdx
def stateBase (s : Cpu) : Val := s.mem.readSize .q (scratchBase s+8#64)
def now (s : Cpu) : Val := s.mem.readSize .q (scratchBase s+24#64)
def recordLength (s : Cpu) : Nat := (s.mem.readSize .q (recordBase s+16#64)).toNat
def recordSize (s : Cpu) : Nat := (s.mem.readSize .q (recordBase s)).toNat
def payloadBase (s : Cpu) : Val := recordBase s + s.mem.readSize .q (recordBase s+8#64)
def continuation (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp
def tableBase (s : Cpu) : Val := stateBase s+2096#64

def recordData (s : Cpu) : List UInt8 :=
  (Discv5.Copy.X86_64.readBytes s.mem (payloadBase s) (recordLength s)).map UInt8.ofBitVec
def keyData (s : Cpu) : Vector UInt8 33 :=
  ⟨((List.range 33).map fun i => UInt8.ofBitVec (s.mem.read (enrBase s+32#64+BitVec.ofNat 64 i))).toArray,
    by simp⟩
def decodedRecord (s : Cpu) (enr : EthLib.Networking.Enr.Enr) : CheckedRecord :=
  ⟨enr,Discv5.LogDistance.X86_64.readNodeId s.mem (enrBase s),keyData s,recordData s⟩
def readEndpoint (m : Mem) (p : Val) : Discv5.ENREndpoint.Endpoint :=
  ⟨m.readSize .q p,m.readSize .q (p+8#64),m.readSize .q (p+16#64),m.readSize .q (p+24#64)⟩
def slotView (s : Cpu) (i : Nat) : Slot :=
  let addr := Discv5.Reference.NodeCount.slotAddress (tableBase s) i
  ⟨Discv5.LogDistance.X86_64.readNodeId s.mem addr,
    s.mem.read (addr+104#64),s.mem.read (addr+105#64),s.mem.readSize .q (addr+112#64),
    s.mem.readSize .q (addr+120#64),readEndpoint s.mem (addr+72#64)⟩
def view (s : Cpu) : Table :=
  ⟨Discv5.LogDistance.X86_64.readNodeId s.mem (stateBase s+72#64),tableBase s,now s,
    s.mem.readSize .q (stateBase s+168#64),Discv5.IPFits.X86_64.policy s,slotView s⟩

inductive Child where
  | endpoint | equal | find | fits | bucket | count | zero | copy
  deriving DecidableEq

def childOffset : Child → Val
  | .endpoint => 1840
  | .equal => 8512
  | .find => 816
  | .fits => 320
  | .bucket => 880
  | .count => 704
  | .zero => 8528
  | .copy => 8544

def childPC (base : Val) (kind : Child) : Val := base - childOffset kind

def childAtOffset : Nat → Option Child
  | 29 => some .endpoint
  | 59 => some .equal
  | 84 => some .find
  | 127 | 178 => some .fits
  | 159 => some .bucket
  | 203 | 236 => some .count
  | 278 => some .zero
  | 348 | 367 | 385 | 426 => some .copy
  | _ => none

/-- The fetched instruction comes from the wrapper or its actual linked child
images, including the IP-admission and bucket nested callees. -/
def linkedFetch (base : Val) (s : Cpu) : Option Instr :=
  (fetch base s).orElse fun _ =>
  (Discv5.ENREndpoint.X86_64.fetch (childPC base .endpoint) s).orElse fun _ =>
  (Discv5.Model.ByteEqual.X86_64.fetch (childPC base .equal) s).orElse fun _ =>
  (Discv5.NodeFind.X86_64.fetch (childPC base .find) s).orElse fun _ =>
  (Discv5.IPFits.X86_64.fetch (childPC base .fits) s).orElse fun _ =>
  (Discv5.Bucket.X86_64.fetch (childPC base .bucket) s).orElse fun _ =>
  (Discv5.Model.NodeCount.X86_64.fetch (childPC base .count) s).orElse fun _ =>
  (Discv5.Zero.X86_64.fetch (childPC base .zero) s).orElse fun _ =>
  Discv5.Copy.X86_64.fetch (childPC base .copy) s

/-- Native leases include the wrapper, all direct children and the two
nested admission leaves plus bucket distance. -/
def stack (s : Cpu) : Region := ⟨s.regs.rsp-192#64,192⟩
def returnSlot (s : Cpu) : Region := ⟨s.regs.rsp,8⟩
def callerCode (s : Cpu) : Region := ⟨s.rip,Image.x86_64.length⟩
def scratch (s : Cpu) : Region := ⟨scratchBase s,32⟩
def enrInput (s : Cpu) : Region := ⟨enrBase s,128⟩
def recordHeader (s : Cpu) : Region := ⟨recordBase s,24⟩
def recordPayload (s : Cpu) : Region := ⟨payloadBase s,recordLength s⟩
def stateHeader (s : Cpu) : Region := ⟨stateBase s,2096⟩
def tableLoan (s : Cpu) : Region := ⟨tableBase s,442*448⟩
def refreshLoan (s : Cpu) : Region := ⟨stateBase s+168#64,8⟩
def childExtent : Child → Nat
  | .endpoint => Discv5.ENREndpoint.Image.x86_64.length
  | .equal => Discv5.Model.ByteEqual.Image.x86_64Bytes.length
  | .find => Discv5.NodeFind.Image.x86_64.length
  | .fits => Discv5.IPFits.Image.x86_64.length
  | .bucket => Discv5.Bucket.X86_64.image.length
  | .count => Discv5.Model.NodeCount.Image.x86_64Bytes.length
  | .zero => Discv5.Zero.X86_64.image.length
  | .copy => Discv5.Copy.Image.x86_64.length

def childCode (s : Cpu) (c : Child) : Region := ⟨childPC s.rip c,childExtent c⟩
def logCode (s : Cpu) : Region :=
  ⟨Discv5.Bucket.X86_64.target (childPC s.rip .bucket),Discv5.LogDistance.X86_64.byteImage.length⟩
def lanCode (s : Cpu) : Region :=
  ⟨Discv5.IPFits.X86_64.lanTarget (childPC s.rip .fits),Discv5.IPLAN.Image.x86_64.length⟩
def prefixCode (s : Cpu) : Region :=
  ⟨Discv5.IPFits.X86_64.prefixTarget (childPC s.rip .fits),Discv5.Model.PrefixEqual.Image.x86_64Bytes.length⟩
def codeRegions (s : Cpu) : List Region :=
  callerCode s :: logCode s :: lanCode s :: prefixCode s ::
    ([.endpoint,.equal,.find,.fits,.bucket,.count,.zero,.copy] : List Child).map (childCode s)
def readRegions (s : Cpu) : List Region :=
  [stack s,returnSlot s,scratch s,enrInput s,recordHeader s,recordPayload s,stateHeader s,tableLoan s]
def writeRegions (s : Cpu) : List Region := [stack s,tableLoan s,refreshLoan s]

structure Grants where
  read : Val → Prop
  write : Val → Prop
  exec : Val → Prop

def Readable (g : Grants) (r : Region) : Prop :=
  ∀ a, r.Contains a → g.read a ∧ canonical a = true
def Writable (g : Grants) (r : Region) : Prop :=
  ∀ a, r.Contains a → g.write a ∧ canonical a = true
def Executable (g : Grants) (r : Region) : Prop :=
  ∀ a, r.Contains a → g.exec a ∧ canonical a = true

/-- The caller establishes the checked ENR provenance and owns the mutable
state and the 192-byte linked stack. Decoder verification is a separate caller obligation. -/
structure Entry (g : Grants) (s : Cpu) (enr : EthLib.Networking.Enr.Enr) : Prop where
  running : s.ms = none
  directionClear : s.flags.df = false
  ownImage : ImageLoaded s.rip s.mem
  endpointImage : Discv5.ENREndpoint.X86_64.ImageLoaded (childPC s.rip .endpoint) s.mem
  equalImage : Discv5.Model.ByteEqual.X86_64.ImageLoaded (childPC s.rip .equal) s.mem
  findImage : Discv5.NodeFind.X86_64.ImageLoaded (childPC s.rip .find) s.mem
  fitsImage : Discv5.IPFits.X86_64.ImageLoaded (childPC s.rip .fits) s.mem
  bucketImage : Discv5.Bucket.X86_64.ImageLoaded (childPC s.rip .bucket) s.mem
  countImage : Discv5.Model.NodeCount.X86_64.ImageLoaded (childPC s.rip .count) s.mem
  zeroImage : Discv5.Zero.X86_64.ImageLoaded (childPC s.rip .zero) s.mem
  copyImage : Discv5.Copy.X86_64.ImageLoaded (childPC s.rip .copy) s.mem
  logImage : Discv5.LogDistance.X86_64.ImageLoaded (logCode s).base s.mem
  lanImage : Discv5.IPLAN.X86_64.ImageLoaded (lanCode s).base s.mem
  prefixImage : Discv5.Model.PrefixEqual.X86_64.ImageLoaded (prefixCode s).base s.mem
  codeBelow : 8544 ≤ s.rip.toNat
  stackLower : 192 ≤ s.regs.rsp.toNat
  stackAlign : s.regs.rsp.toNat%16 = 8
  scratchAlign : (scratchBase s).toNat%8 = 0
  enrAlign : (enrBase s).toNat%8 = 0
  recordAlign : (recordBase s).toNat%8 = 0
  stateAlign : (stateBase s).toNat%8 = 0
  stateExtent : (stateBase s).toNat+2096+442*448 ≤ 2^64
  bufferExtent : (recordBase s).toNat+recordSize s ≤ 2^64
  payloadOffset : 24 ≤ (s.mem.readSize .q (recordBase s+8#64)).toNat
  payloadFit : (s.mem.readSize .q (recordBase s+8#64)).toNat+recordLength s ≤ recordSize s
  recordBound : 0 < recordLength s ∧ recordLength s ≤ 300
  provenance : CheckedProvenance (decodedRecord s enr)
  endpointFields : ∃ ip ip6 udp udp6, Discv5.ENREndpoint.DecodedLayout enr
    (Discv5.ENREndpoint.X86_64.fields s.mem (enrBase s)) ip ip6 udp udp6
  sequence : s.mem.readSize .q (enrBase s+72#64) = BitVec.ofNat 64 enr.seq.toNat
  prefix4 : (view s).policy.ipv4Prefix.toNat ≤ 32
  prefix6 : (view s).policy.ipv6Prefix.toNat ≤ 128
  readValid : ∀ r ∈ readRegions s, r.Valid
  writeValid : ∀ r ∈ writeRegions s, r.Valid
  codeValid : ∀ r ∈ codeRegions s, r.Valid
  readGrant : ∀ r ∈ readRegions s, Readable g r
  writeGrant : ∀ r ∈ writeRegions s, Writable g r
  codeGrant : ∀ r ∈ codeRegions s, Executable g r
  payloadSeparate : (stack s).Disjoint (recordPayload s)
  stackSeparate : ∀ r ∈ readRegions s ++ codeRegions s, r ≠ stack s → (stack s).Disjoint r
  portableSeparate : ∀ output ∈ [tableLoan s,refreshLoan s], ∀ input ∈
    [scratch s,enrInput s,recordHeader s,recordPayload s,stack s,returnSlot s] ++ codeRegions s, output.Disjoint input
  returnCanonical : canonical (continuation s) = true
  returnExecutable : g.exec (continuation s)
  returnOutside : ∀ r ∈ codeRegions s, ¬r.Contains (continuation s)
  returnPreserved : ∀ r ∈ writeRegions s, ∀ i < 1, ¬r.Contains (continuation s+BitVec.ofNat 64 i)

structure Access where
  pc : Val
  length : Nat
  read : Option (Val × Nat) := none
  write : Option (Val × Nat) := none
  deriving DecidableEq

def observe (s : Cpu) (i : Instr) : Access :=
  let next := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .push .q _ | .call (.rel _) => ⟨s.rip, i.len, none, some (s.regs.rsp-8#64,8)⟩
  | .pop .q _ | .ret => ⟨s.rip, i.len, some (s.regs.rsp,8), none⟩
  | .mov size (.reg _) (.mem a) => ⟨s.rip, i.len, some (a.addr s next,size.bytes), none⟩
  | .mov size (.mem a) _ => ⟨s.rip, i.len, none, some (a.addr s next,size.bytes)⟩
  | .movx .zero .d .b _ (.mem a) => ⟨s.rip, i.len, some (a.addr s next,1), none⟩
  | .bin .cmp size (.mem a) _ | .bin .test size (.mem a) _ =>
      ⟨s.rip, i.len, some (a.addr s next,size.bytes), none⟩
  | .bin _ size (.reg _) (.mem a) =>
      ⟨s.rip, i.len, some (a.addr s next,size.bytes), none⟩
  | .bin _ size (.mem a) _ | .un _ size (.mem a) =>
      ⟨s.rip, i.len, some (a.addr s next,size.bytes), some (a.addr s next,size.bytes)⟩
  | .repstrop .rep .movs .b =>
      if s.regs.rcx = 0 then ⟨s.rip,i.len,none,none⟩
      else ⟨s.rip,i.len,some (s.regs.rsi,1),some (s.regs.rdi,1)⟩
  | .repstrop .rep .stos .b =>
      if s.regs.rcx = 0 then ⟨s.rip,i.len,none,none⟩
      else ⟨s.rip,i.len,none,some (s.regs.rdi,1)⟩
  | _ => ⟨s.rip,i.len,none,none⟩

inductive Replay (base stop : Val) : Cpu → List Access → Cpu → Prop where
  | done (s : Cpu) : Replay base stop s [] s
  | next {s t : Cpu} {i : Instr} {events : List Access}
      (live : s.ms = none) (inside : s.rip ≠ stop) (fetched : linkedFetch base s = some i)
      (rest : Replay base stop (step i s) events t) :
      Replay base stop s (observe s i :: events) t

end Discv5.NodeAdd.X86_64
