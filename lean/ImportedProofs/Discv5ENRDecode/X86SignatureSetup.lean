import ImportedProofs.Discv5ENRDecode.X86NodeStep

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

open Rlp.Reference (Record recordAt)
open Portable (wireRowBytes)
open EthLib.Networking.Enr (KEY_ID KEY_IP KEY_IP6 KEY_UDP KEY_UDP6)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000



variable {i n extent : Nat} {v : Cpu} {key value : Record}

open Rlp.Reference (WellFormed)

variable {prev : Option Record} {flags : Val}

open Discv5.Baseline (Region)
open Discv5.Copy.X86_64 (Observation readBytes)
open Crypto.X86_64 (Event)
open EthLib.Networking.Enr (Enr)

variable {sig : Record} {src dst : Val} {events : List Observation} {record : Enr} {point : ByteArray}

def signaturePtr (s : Cpu) := s.regs.get .rsi + 8#64
def signatureRow (t : Cpu) := loadWord t .rcx .rsp 40 5
def offsetOfSignature (t : Cpu) (reg : GPR) := loadWord (signatureRow t) reg .rcx 8 4
def signatureSetup (t : Cpu) :=
  setImmediate (moveAddress (addReg (offsetOfSignature t .rsi) .rsi .r13 3) .rdi .rbp 8 4) .rdx 64 5

theorem ScanState.signature_offset (r : ScanState s t a off wire rows) (g : TableRights s a)
    (reg : GPR) (inside : 1 < rows.size) :
    Run a t [⟨.mov .q (.reg .rcx) (.mem (baseAddress .rsp 40)), 5⟩,
      ⟨.mov .q (.reg reg) (.mem (baseAddress .rcx 8)), 4⟩] (offsetOfSignature t reg) ∧
    (offsetOfSignature t reg).regs.get reg = BitVec.ofNat 64 (recordAt rows 1).offset := by
  have sp : t.regs.get .rsp = localBase s := r.regs.stack
  have first := run_load a t .rcx .rsp 40 5 r.regs.live (by rw [sp]; exact g.load 40 (by decide))
  have row : (signatureRow t).regs.get .rcx = rowPtr s 1 := by
    change t.mem.readSize .q (t.regs.get .rsp + 40#64) = _
    rw [sp]; exact r.signature
  have second := run_load a (signatureRow t) reg .rcx 8 4 first.live (by
    rw [row, rowPtr, BitVec.add_assoc]; exact g.read 64 (by decide))
  refine ⟨first.append second, ?_⟩
  unfold offsetOfSignature loadWord
  rw [Regs.get_set_same, row]
  exact (r.table.row 1 inside).offset

theorem ScanState.signature_setup (r : ScanState s t a off wire rows)
    (ctx : ScanContext base layout a s extent off wire) (img : ScanImages base layout t)
    (pc : t.rip = base + 994#64) (inside : 1 < rows.size) :
    LinkedReplay (family base layout) a t (parentTrace Block.at994.ops t) (signatureSetup t) ∧
    ScanState s (signatureSetup t) a off wire rows ∧ (signatureSetup t).rip = base + 1015#64 ∧
    (signatureSetup t).regs.get .rdi = signaturePtr s ∧
    (signatureSetup t).regs.get .rsi = keyAddress s off (recordAt rows 1) ∧
    ((signatureSetup t).regs.get .rdx).toNat = 64 := by
  obtain ⟨first, offset⟩ := r.signature_offset ctx.table .rsi inside
  have plus := run_add a _ .rsi .r13 3 first.live
  have dest := run_lea a _ .rdi .rbp 8 4 plus.live
  have size := run_small a _ .rdx 64 dest.live (by intro; rfl)
  have run : Run a t Block.at994.ops (signatureSetup t) := first.append (plus.append (dest.append size))
  refine ⟨run.replay (b := .at994) pc img.parent ctx.mapping.code, ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩,
    r.payload, r.bytes, r.signature, r.seq⟩, ?_, ?_, ?_, rfl⟩
  · simp only [signatureSetup, setImmediate, moveAddress, addReg, offsetOfSignature, signatureRow,
      loadWord, pc, BitVec.add_assoc]; rfl
  · change t.regs.get .rbp + 8#64 = _
    rw [r.regs.scratch]; rfl
  · change (offsetOfSignature t .rsi).regs.get .rsi + t.regs.get .r13 = _
    rw [offset, r.payload, BitVec.add_comm]; rfl

end Discv5.ENRDecode.X86_64
