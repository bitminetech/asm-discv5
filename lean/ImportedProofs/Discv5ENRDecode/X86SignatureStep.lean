import ImportedProofs.Discv5ENRDecode.X86WorkCopy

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

structure SignatureStep (base : Val) (layout : LinkLayout) (a : Authority) (s t u : Cpu)
    (off : Nat) (rows : Array Record) (events : List Observation) : Prop where
  setup : LinkedReplay (family base layout) a t (parentTrace Block.at994.ops t) (signatureSetup t)
  call : Copied base layout a .address (signatureSetup t) u (keyAddress s off (recordAt rows 1))
    (signaturePtr s) 64 events
  visible : seenCopy layout .address (signatureSetup t) events =
    copyEvents base (localBase s) (keyAddress s off (recordAt rows 1)) (signaturePtr s) layout .address 64

theorem ScanState.copy_signature (r : ScanState s t a off wire rows)
    (ctx : ScanContext base layout a s extent off wire) (img : ScanImages base layout t)
    (pc : t.rip = base + 994#64) (w : WorkBuffer base a s off wire)
    (wf : WellFormed rows wire) (shape : Portable.acceptedPrefix wire rows)
    (required : RequiredRecord wire rows record point) :
    ∃ u events, SignatureStep base layout a s t u off rows events ∧
      Stable a t u ∧ ScanState s u a off wire rows ∧ u.rip = base + 1020#64 ∧
      Unchanged t.mem u.mem (outputBase s) 3208 ∧
      readOctets u.mem (signaturePtr s) 64 = record.signature.data.toList := by
  obtain ⟨inside, kind, len⟩ := shape.2.1
  have row := (wf.record 1 inside).2.2
  rw [kind] at row
  have area := w.slice r ctx row.2 (j := 8) (by rw [len]; decide)
  rw [len] at area
  obtain ⟨setup, state, here, dst, src, count⟩ := r.signature_setup ctx img pc inside
  have same : Stable a t (signatureSetup t) := setup.keeps_unwritable
  have current := same.scan ctx img
  obtain ⟨u, events, copy⟩ := IsCopy.address.invoke ctx.mapping.toClearRights ctx.copy state.regs
    here current.parent current.copy dst src count area
  obtain ⟨after, saved⟩ := copy.work_frame (j := 8) state ctx w (by decide)
  refine ⟨u, events, ⟨setup, copy, copy.events state.regs here dst src count⟩, same.trans copy.stable, after, copy.pc, saved, ?_⟩
  rw [required.signature, ← len]
  exact Copied.row (by rw [len]; exact copy) state ctx row.2

end Discv5.ENRDecode.X86_64
