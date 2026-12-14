import ImportedProofs.Discv5ENRDecode.X86BadLength
import ImportedProofs.Discv5ENRDecode.X86ParseSetup

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

def parseBase (base : Val) (layout : LinkLayout) := base + BitVec.ofInt 64 (rlpOffset layout)

def parseCall (base : Val) (layout : LinkLayout) (t : Cpu) :=
  Edge.parse.enter layout base (parseSetup (lengthState t))

def parseTrace (layout : LinkLayout) (t : Cpu) :=
  let u := lengthState t
  let v := parseSetup u
  (lengthTrace t ++ parentTrace Block.at80.ops u) ++
    [(v.rip, Edge.parse.branch layout, [⟨true, v.regs.get .rsp - 8#64, 8⟩])]

def itemsPtr (s : Cpu) := s.regs.get .rsi + 480#64

structure ParseRights (base : Val) (layout : LinkLayout) (a : Authority) (s : Cpu)
    (wire : ByteArray) : Prop extends CountRights base layout a s wire where
  targetPC : canonical (parseBase base layout) = true
  offsetRead : DataPermitted a ⟨false, s.regs.get .rdi + 8#64, 8⟩
  tableWrite : DataPermitted a ⟨true, itemsPtr s, 8⟩

variable {base : Val} {layout : LinkLayout} {a : Authority} {s t : Cpu}
  {wire : ByteArray} {events : List Discv5.Zero.X86_64.Observation}

structure ParseRegisters (s u : Cpu) : Prop where
  live : u.ms = none
  forward : u.flags.df = false
  stack : u.regs.get .rsp = s.regs.get .rsp - 104#64
  input : u.regs.get .rbx = s.regs.get .rdi
  scratch : u.regs.get .rbp = s.regs.get .rsi
  output : u.regs.get .r12 = s.regs.get .rdx

theorem Cleared.length_registers (run : Cleared base layout a s t events) :
    ParseRegisters s (lengthState t) := by
  unfold lengthState
  split <;> exact ⟨run.live, run.forward, run.stack, run.input, run.scratch, run.output⟩

theorem ParseRegisters.slot {u : Cpu} (regs : ParseRegisters s u) :
    (parseSetup u).regs.get .rsp - 8#64 = callSlot s := by
  change u.regs.get .rsp - 8#64 = _
  rw [regs.stack, callSlot, BitVec.sub_sub]; rfl

theorem ParseRights.to_parse (h : ParseRights base layout a s wire)
    (run : Cleared base layout a s t events) (len : 0 < wire.size ∧ wire.size ≤ 300) :
    LinkedReplay (family base layout) a t (parseTrace layout t) (parseCall base layout t) := by
  obtain ⟨checked, frame, pc⟩ := h.toCountRights.checked run
  rw [if_neg (by omega)] at pc
  have regs := run.length_registers
  have read : DataPermitted a ⟨false, (lengthState t).regs.get .rbx + 8#64, 8⟩ := by
    rw [regs.input]; exact h.offsetRead
  have write : DataPermitted a ⟨true, tablePtr (lengthState t), 8⟩ := by
    rw [tablePtr, regs.scratch]; exact h.tableWrite
  have image := run.image h.toClearRights
  have loadedAt := checked.keeps_code ⟨h.code.code, h.code.separate⟩ image
  have effect := parse_setup _ frame.live
  have setup := Block.replay .at80 pc loadedAt h.code (parse_grants _ _ frame.live read write)
    (by rw [effect]; exact frame.live)
  rw [effect] at setup
  have ready := checked.append setup
  have next : (parseSetup (lengthState t)).rip = base + BitVec.ofNat 64 Edge.parse.offset := by
    change (lengthState t).rip + 24#64 = _
    rw [pc, BitVec.add_assoc]; rfl
  have push : DataPermitted a ⟨true, (parseSetup (lengthState t)).regs.get .rsp - 8#64, 8⟩ := by
    rw [regs.slot]
    rintro _ ⟨i, inside, rfl⟩
    have g := h.linkGranted _ (Discv5.Bucket.X86_64.offset_in h.linkValid inside)
    exact ⟨g.2.2, g.2.1⟩
  exact ready.append (Edge.parse.replay next frame.live
    (ready.keeps_code ⟨h.code.code, h.code.separate⟩ image) h.code push h.targetPC)

theorem parse_link (base : Val) (layout : LinkLayout) (t : Cpu) :
    let c := parseCall base layout t
    c.mem.readSize .q (c.regs.get .rsp) = base + 109#64 :=
  Discv5.Bucket.X86_64.read_write_word _ _ _

theorem Cleared.parse_memory (run : Cleared base layout a s t events) :
    (parseCall base layout t).mem =
      (t.mem.writeSize .q (itemsPtr s) 9624#64).writeSize .q (callSlot s) (base + 109#64) := by
  have mem : (lengthState t).mem = t.mem := by unfold lengthState; split <;> rfl
  have regs := run.length_registers
  change ((lengthState t).mem.writeSize .q (tablePtr (lengthState t)) 9624#64).writeSize .q
    ((parseSetup (lengthState t)).regs.get .rsp - 8#64) (base + 109#64) = _
  rw [regs.slot, mem, tablePtr, regs.scratch, itemsPtr]

end Discv5.ENRDecode.X86_64
