import ImportedProofs.Discv5ENRDecode.X86HeaderBytes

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
theorem HeaderRun.after (run : HeaderRun base layout a s t u wire rows obs)
    (r : ParseRegisters s t) :
    ParseRegisters s u ∧ u.regs.get .r13 = t.regs.get .r13 ∧
    u.regs.get .r14 = t.regs.get .r14 ∧ u.regs.get .r15 = t.regs.get .r15 := by
  have h := run.kept.symm
  have source := congrArg (fun z : Cpu => z.regs.r13) h
  have table := congrArg (fun z : Cpu => z.regs.r14) h
  have cursor := congrArg (fun z : Cpu => z.regs.r15) h
  exact ⟨⟨run.live, (congrArg (fun z : Cpu => z.flags.df) h).trans r.forward, run.sp.trans r.stack,
    (congrArg (fun z : Cpu => z.regs.rbx) h).trans r.input,
    (congrArg (fun z : Cpu => z.regs.rbp) h).trans r.scratch,
    (congrArg (fun z : Cpu => z.regs.r12) h).trans r.output⟩,
    source, table, cursor⟩

theorem HeaderRun.changes (run : HeaderRun base layout a s t u wire rows obs) :
    ChangesOnly (headerChild base layout t).mem u.mem (contentPtr s) (headerSize wire rows) := by
  intro q away
  apply run.outside
  intro hit
  obtain ⟨i, hi, eq⟩ := region_index hit
  exact away i hi eq

theorem HeaderRun.stable (run : HeaderRun base layout a s t u wire rows obs)
    (w : WorkBuffer base a s off wire) (small : wire.size ≤ 300) : Stable a t u := by
  intro q fixed
  refine (run.outside q ?_).trans (run.call.keeps_unwritable q fixed)
  intro hit
  have bound := header_size (rows := rows) small
  exact fixed (w.writable q (w.contains (j := 72) (n := headerSize wire rows) (by omega) hit))

theorem HeaderRun.preserves (run : HeaderRun base layout a s t u wire rows obs)
    (r : ScanState s t a off wire rows) (ctx : ScanContext base layout a s extent off wire)
    (w : WorkBuffer base a s off wire) (ready : ContentReady s t wire rows) :
    ScanState s u a off wire rows ∧ Unchanged t.mem u.mem (outputBase s) 3208 ∧
    Unchanged t.mem u.mem (signaturePtr s) 64 ∧
    u.regs.get .r15 = BitVec.ofNat 64 (contentStart rows) ∧
    localRead s u.mem 8 = BitVec.ofNat 64 (contentSize wire rows) := by
  have link := Edge.header.field_frame r.regs ctx.mapping ctx.input
  have bound := header_size (rows := rows) ctx.small
  have fits : 72 + headerSize wire rows ≤ 480 := by omega
  have change : ChangesOnly (headerChild base layout t).mem u.mem
      (s.regs.get .rsi + BitVec.ofNat 64 72) (headerSize wire rows) := run.changes
  have unchanged : Unchanged (headerChild base layout t).mem u.mem (outputBase s) 3208 :=
    w.keeps run.changes fits fun _ hi => w.output _ (offset_in ctx.mapping.outputValid hi)
  have frame : FieldFrame s off wire (headerChild base layout t).mem u.mem :=
    ⟨⟨w.keeps run.changes fits w.locals, w.keeps run.changes fits w.saved, w.keeps run.changes fits w.items⟩,
      w.keeps run.changes fits w.wireBytes, unchanged.word (j := 72) (by decide)⟩
  obtain ⟨regs, payload, root, suffix⟩ := run.after r.regs
  have both := link.trans frame
  have before := w.link_frame r.regs ctx.mapping.toClearRights .header
  refine ⟨both.scan r regs root payload, (Edge.header.output r.regs ctx.mapping.toClearRights).trans unchanged,
    (before.subrange (by decide : 8 + 64 ≤ 480)).trans ?_, suffix.trans ready.start,
    (both.frame.locals.word (j := 8) (by decide)).trans ready.length⟩
  exact change.subrange (by omega) (by decide : 8 + 64 ≤ 3208) (by omega)

end Discv5.ENRDecode.X86_64
