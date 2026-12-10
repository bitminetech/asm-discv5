import Models.Discv5NodeAddX86_64Boundary
import Models.Discv5ENREndpointX86_64Trace

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline Discv5.NodeAdd

structure PublicSlotEq (a b : Slot) : Prop where
  marker : a.marker = b.marker
  bucket : a.bucket = b.bucket
  sequence : a.sequence = b.sequence
  added : a.added = b.added
  endpoint : a.endpoint = b.endpoint
  identifier : a.marker ≠ 0#8 → a.id = b.id

def inputFields (s : Cpu) := Discv5.ENREndpoint.X86_64.fields s.mem (enrBase s)

structure PublicEq (a b : Cpu) (left right : EthLib.Networking.Enr.Enr) : Prop where
  pc : a.rip = b.rip
  sp : a.regs.rsp = b.regs.rsp
  continuation : continuation a = continuation b
  scratch : scratchBase a = scratchBase b
  enrAddress : enrBase a = enrBase b
  recordAddress : recordBase a = recordBase b
  payloadAddress : payloadBase a = payloadBase b
  payloadLength : recordLength a = recordLength b
  stateAddress : stateBase a = stateBase b
  localId : (view a).localId = (view b).localId
  nodeId : (decodedRecord a left).id = (decodedRecord b right).id
  sequence : left.seq = right.seq
  endpointProjection : udpProjection left = udpProjection right
  layout4 : Discv5.ENREndpoint.X86_64.route4 (inputFields a) = Discv5.ENREndpoint.X86_64.route4 (inputFields b)
  layout6 : Discv5.ENREndpoint.X86_64.route6 (inputFields a) = Discv5.ENREndpoint.X86_64.route6 (inputFields b)
  specific6 : (inputFields a).presence.getLsbD 3 = (inputFields b).presence.getLsbD 3
  inherit4 : (inputFields a).presence.getLsbD 1 = (inputFields b).presence.getLsbD 1
  zeroPort4 : (inputFields a).port4 = 0#64 ↔ (inputFields b).port4 = 0#64
  zeroPort6 : (inputFields a).port6 = 0#64 ↔ (inputFields b).port6 = 0#64
  policy : (view a).policy = (view b).policy
  now : (view a).now = (view b).now
  refresh : (view a).nextRefresh = (view b).nextRefresh
  slots : ∀ i, i < Discv5.Reference.NodeCount.slots → PublicSlotEq ((view a).slots i) ((view b).slots i)

def slotWordByte (v : Val) (i : Nat) : BitVec 8 := (v >>> (8 * i)).setWidth 8

def installedByte (initial : Cpu) (enr : EthLib.Networking.Enr.Enr)
    (endpointByte : Nat → BitVec 8) (marker bucket : BitVec 8) (i : Nat) : BitVec 8 :=
  if 144 ≤ i ∧ i < 144 + recordLength initial then
    initial.mem.read (payloadBase initial + BitVec.ofNat 64 (i-144))
  else if 136 ≤ i ∧ i < 136+8 then slotWordByte (BitVec.ofNat 64 (recordLength initial)) (i-136)
  else if 112 ≤ i ∧ i < 112+8 then slotWordByte (BitVec.ofNat 64 enr.seq.toNat) (i-112)
  else if 72 ≤ i ∧ i < 72+32 then endpointByte (i - 72)
  else if 32 ≤ i ∧ i < 32+33 then initial.mem.read (enrBase initial + BitVec.ofNat 64 i)
  else if i < 32 then initial.mem.read (enrBase initial + BitVec.ofNat 64 i)
  else if 128 ≤ i ∧ i < 128+8 then slotWordByte (now initial) (i-128)
  else if 120 ≤ i ∧ i < 120+8 then slotWordByte (now initial) (i-120)
  else if 105 ≤ i ∧ i < 105+1 then bucket
  else if 104 ≤ i ∧ i < 104+1 then marker
  else 0

def endpointByte (ep : Discv5.ENREndpoint.Endpoint) (i : Nat) : BitVec 8 :=
  if i < 8 then slotWordByte ep.port i
  else if i < 16 then slotWordByte ep.family (i-8)
  else if i < 24 then slotWordByte ep.low (i-16)
  else slotWordByte ep.high (i-24)

def refreshedByte (initial : Cpu) (enr : EthLib.Networking.Enr.Enr)
    (ep : Discv5.ENREndpoint.Endpoint) (slot : Val) (i : Nat) : BitVec 8 :=
  if 144 ≤ i ∧ i < 144 + recordLength initial then
    initial.mem.read (payloadBase initial + BitVec.ofNat 64 (i-144))
  else if 136 ≤ i ∧ i < 136+8 then slotWordByte (BitVec.ofNat 64 (recordLength initial)) (i-136)
  else if 112 ≤ i ∧ i < 112+8 then slotWordByte (BitVec.ofNat 64 enr.seq.toNat) (i-112)
  else if 72 ≤ i ∧ i < 72+32 then endpointByte ep (i - 72)
  else if 32 ≤ i ∧ i < 32+33 then initial.mem.read (enrBase initial + BitVec.ofNat 64 i)
  else if i < 32 then initial.mem.read (enrBase initial + BitVec.ofNat 64 i)
  else initial.mem.read (slot + BitVec.ofNat 64 i)

def Nonvolatile (initial finished : Cpu) : Prop :=
  finished.regs.rbx = initial.regs.rbx ∧ finished.regs.rbp = initial.regs.rbp ∧
  finished.regs.r12 = initial.regs.r12 ∧ finished.regs.r13 = initial.regs.r13 ∧
  finished.regs.r14 = initial.regs.r14 ∧ finished.regs.r15 = initial.regs.r15

def decisionPointer (s : Cpu) : Decision → Val
  | .omit => 0#64
  | .retain i | .refresh i _ | .install i _ _ _ => slotAddress (view s) i

def InstalledBytes (initial finished : Cpu) (enr : EthLib.Networking.Enr.Enr)
    (slot : Val) (marker bucket : BitVec 8) : Prop :=
  ∀ i < 448, finished.mem.read (slot + BitVec.ofNat 64 i) =
    installedByte initial enr (endpointByte (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).2) marker bucket i

def ByteGranted (g : Grants) (s : Cpu) (event : Access) : Prop :=
  (∀ j < event.length, ∃ loan ∈ codeRegions s,
    loan.Contains (event.pc + BitVec.ofNat 64 j) ∧ g.exec (event.pc + BitVec.ofNat 64 j)) ∧
  (∀ a n, event.read = some (a,n) → ∀ j < n, ∃ loan ∈ readRegions s,
    loan.Contains (a + BitVec.ofNat 64 j) ∧ g.read (a + BitVec.ofNat 64 j)) ∧
  (∀ a n, event.write = some (a,n) → ∀ j < n, ∃ loan ∈ writeRegions s,
    loan.Contains (a + BitVec.ofNat 64 j) ∧ g.write (a + BitVec.ofNat 64 j))

def AllByteGranted (g : Grants) (s : Cpu) (events : List Access) : Prop :=
  ∀ event ∈ events, ByteGranted g s event

def Rollback (initial final : Cpu) : Prop :=
  final.regs.rax = 0#64 → ∀ p, ¬(stack initial).Contains p → final.mem.read p = initial.mem.read p

def platformState (s : Cpu) := (s.fsBase,s.gsBase,s.flags.df,s.oracle.bits,s.xmm,s.mmx,s.mxcsr)

def platformOrdinary : Op → Bool
  | .push .. | .pop .. | .bin .. | .un .. | .mov .. | .movx .. | .lea .. |
    .imulr .. | .jcc .. | .jmp .. | .call .. | .ret | .cmov .. | .shift .. | .setcc .. | .bswap .. => true
  | _ => false

def lowRegister : Operand → Bool
  | .reg _ false => true
  | _ => false

def registerOrImmediate : Operand → Bool
  | .imm _ => true
  | operand => lowRegister operand

def moveAccess (dst src : Operand) : Bool :=
  if dst.isMem then registerOrImmediate src
  else lowRegister dst && (src.isMem || registerOrImmediate src)

def binaryAccess (kind : BinKind) (dst src : Operand) : Bool :=
  if dst.isMem then decide (kind = .cmp) && registerOrImmediate src
  else lowRegister dst && (src.isMem || registerOrImmediate src)

def accessSupported : Op → Bool
  | .push sz src | .pop sz src => decide (sz = .q) && lowRegister src
  | .call target | .jmp target => match target with | .rel _ => true | _ => false
  | .ret => true
  | .mov _ dst src => moveAccess dst src
  | .movx kind dstSz srcSz _ src =>
    decide (kind = .zero ∧ dstSz = .d ∧ srcSz = .b) && src.isMem
  | .bin kind _ dst src => binaryAccess kind dst src
  | .un kind sz dest => lowRegister dest || (decide (kind = .inc ∧ sz = .q) && dest.isMem)
  | .lea .. | .jcc .. | .bswap .. => true
  | .cmov _ _ _ src | .shift _ _ src _ | .setcc _ src => lowRegister src
  | _ => false

def platformSupported (i : Instr) : Bool :=
  (platformOrdinary i.op && accessSupported i.op) || (decide (i = Discv5.Copy.X86_64.copyBytes)) ||
    (decide (i = Discv5.Zero.X86_64.zeroBytes)) ||
    (decide (i = ⟨.bitcnt .bsr .q .rdx (.reg .rdx), 4⟩))

/-- A peer byte outside the full declared text, read, and write loans. -/
def PeerOutside (initial : Cpu) (address : Val) : Prop :=
  ∀ region, region ∈ codeRegions initial ++ readRegions initial ++ writeRegions initial → ¬region.Contains address

def BytePatch (original patched : Cpu) (address : Val) (byte : BitVec 8) : Prop :=
  patched = {original with mem := patched.mem} ∧
    ∀ a, patched.mem.read a = (original.mem.write address byte).read a


def Completed (initial finished : Cpu) (events : List Access) : Prop :=
  Replay initial.rip (continuation initial) initial events finished ∧ finished.rip = continuation initial

def prefixStackSafe (initial current : Cpu) : Prop :=
  if current.rip = continuation initial then current.regs.rsp = initial.regs.rsp + 8#64
  else (stack initial).base.toNat ≤ current.regs.rsp.toNat ∧ current.regs.rsp.toNat ≤ initial.regs.rsp.toNat

def nextRefresh (s : Cpu) : Val := (view s).nextRefresh

def time (charge : Access → Nat) (events : List Access) : Nat := (events.map charge).sum

end Discv5.NodeAdd.X86_64
