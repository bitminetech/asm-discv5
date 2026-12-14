import ImportedProofs.Discv5ENRDecode.X86Suffix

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

open Discv5.Bucket.X86_64 (offset_in)
open Discv5.RLPHeader.X86_64 (Access Entry ImageLoaded continuation code output result returnSlot)
open Discv5.RLPHeader (ValidBase reference_bound ethlibReference ethlibReference_eq)
variable {obs : List Access}

open Discv5.RLPHeader.X86_64 (Completed Granted protectedState writeBytes)
open EthLib.Serialization.Rlp (lengthPrefix)
def suffixAddr : Ea := {base := some .r13, index := some .r15}
def suffixSource (t : Cpu) :=
  {t with regs := t.regs.set .rsi (t.regs.get .r13 + t.regs.get .r15), rip := t.rip + 5#64}

def suffixSetup (t : Cpu) := loadWord (suffixSource (copyReg t .rdi .rax)) .rdx .rsp 8 5

theorem run_suffixSource (a : Authority) (t : Cpu) (live : t.ms = none) :
    Run a t [⟨.lea .q .rsi suffixAddr, 5⟩] (suffixSource t) := by
  refine ⟨⟨⟨[], rfl, by simp⟩, trivial⟩, ?_, live⟩
  simp only [execute, List.foldl_cons, List.foldl_nil]
  rw [step_lea _ _ _ live rfl]
  simp [suffixSource, suffixAddr, Scale.toVal, Ea.offset, Value.writeView_q]

theorem suffix_pointer :
    contentPtr s + BitVec.ofNat 64 (headerSize wire rows) = workPtr s (suffixSlot wire rows) := by
  rw [contentPtr, workPtr, workPtr, suffixSlot, BitVec.add_assoc, BitVec.ofNat_add]

theorem ScanState.suffix_setup (r : ScanState s t a off wire rows)
    (ctx : ScanContext base layout a s extent off wire) (img : ScanImages base layout t)
    (pc : t.rip = base + 1066#64) (endPtr : t.regs.rax = contentPtr s + BitVec.ofNat 64 (headerSize wire rows))
    (pos : t.regs.get .r15 = BitVec.ofNat 64 (contentStart rows))
    (size : localRead s t.mem 8 = BitVec.ofNat 64 (contentSize wire rows)) :
    LinkedReplay (family base layout) a t (parentTrace Block.at1066.ops t) (suffixSetup t) ∧
    ScanState s (suffixSetup t) a off wire rows ∧ (suffixSetup t).rip = base + 1079#64 ∧
    (suffixSetup t).regs.get .rdi = workPtr s (suffixSlot wire rows) ∧
    (suffixSetup t).regs.get .rsi = keyAddress s off (suffixRow wire rows) ∧
    (suffixSetup t).regs.get .rdx = BitVec.ofNat 64 (contentSize wire rows) := by
  have dest := run_copyReg a t .rdi .rax r.regs.live
  have source := run_suffixSource a _ dest.live
  have load := run_load a _ .rdx .rsp 8 5 source.live (by
    change DataPermitted a ⟨false, t.regs.get .rsp + 8#64, 8⟩
    rw [r.regs.stack]; exact ctx.table.load 8 (by decide))
  have run : Run a t Block.at1066.ops (suffixSetup t) := dest.append (source.append load)
  refine ⟨run.replay (b := .at1066) pc img.parent ctx.mapping.code, ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩,
    r.payload, r.bytes, r.signature, r.seq⟩, ?_,
    endPtr.trans suffix_pointer, ?_, ?_⟩
  · simp only [suffixSetup, loadWord, suffixSource, copyReg, pc, BitVec.add_assoc]; rfl
  · change t.regs.get .r13 + t.regs.get .r15 = _
    rw [r.payload, pos]; rfl
  · change t.mem.readSize .q (t.regs.get .rsp + 8#64) = _
    rw [r.regs.stack]; exact size

end Discv5.ENRDecode.X86_64
