import ImportedProofs.Discv5ENRDecode.X86ContentSetup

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

theorem ScanState.content_frame (r : ScanState s t a off wire rows)
    (ctx : ScanContext base layout a s extent off wire) (w : WorkBuffer base a s off wire)
    (mem : (headerSetup t).mem = localWrite s t.mem 8 (BitVec.ofNat 64 (contentSize wire rows))) :
    ScanState s (headerSetup t) a off wire rows ∧
    Unchanged t.mem (headerSetup t).mem (outputBase s) 3208 ∧
    Unchanged t.mem (headerSetup t).mem (s.regs.get .rsi) 480 := by
  have out : Unchanged t.mem (headerSetup t).mem (outputBase s) 3208 := by
    rw [mem]; exact local_output ctx.output ctx.mapping.outputValid (by decide)
  have frame := r.frame.local_write (u := headerSetup t) r.regs.live rfl (by decide : 8 + 8 ≤ 56) mem
  refine ⟨⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    frame, ?_, r.root, ?_⟩, r.payload, ?_, ?_, ?_⟩, out, ?_⟩
  · rw [mem]; exact r.table.local_write ctx.table (by decide) _
  · have count : localRead s (headerSetup t).mem 0 = localRead s t.mem 0 := by
      rw [mem, local_same (by decide) (by decide) (by decide)]
    simp only [localRead, BitVec.add_zero] at count
    exact count.trans r.count
  · rw [mem]; exact ctx.input.store r.bytes (by decide) _
  · rw [mem, local_same (by decide) (by decide) (by decide)]; exact r.signature
  · rw [outputRead, out.word (j := 72) (by decide)]; exact r.seq
  · rw [mem, localWrite]
    apply (changes_word _ _ _).away
    intro i hi b hb eq
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
    apply w.locals (8 + b) (by omega)
    rw [← eq]
    exact offset_in w.valid hi

end Discv5.ENRDecode.X86_64
