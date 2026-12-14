import ImportedProofs.Discv5ENRDecode.X86CheckWidth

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

open Rlp.Reference (Record)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

variable {key value : Record}

def idSize (t : Cpu) := checkSize t .r9 2 .ne 573 6

theorem ScanState.identity_size (r : ScanState s t a off wire rows)
    (pc : t.rip = base + 575#64) (image : loaded (chunks layout) base t)
    (code : CodeAuthority (chunks layout) base a) (args : Dispatch base s t off key value)
    (bound : value.length ≤ 300) :
    LinkedReplay (family base layout) a t (parentTrace Block.at575.ops t) (idSize t) ∧
    ScanState s (idSize t) a off wire rows ∧ Dispatch base s (idSize t) off key value ∧
    (idSize t).rip = if value.length = 2 then base + 585#64 else base + 1158#64 := by
  have run : Run a t Block.at575.ops (idSize t) :=
    run_size a t .r9 2 .ne 573 6 r.regs.live (by
      simp only [pc, BitVec.add_assoc]; exact (code.code 1158 (by rw [size_eq]; decide)).1)
  refine ⟨run.replay (b := .at575) pc image code, ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩,
    r.payload, r.bytes, r.signature, r.seq⟩,
    ⟨⟨args.keyArgs.ptr, args.keyArgs.width⟩, args.payload, args.size, args.names⟩, ?_⟩
  have cmp := size_branch .r9 2 573 6 _ bound args.size (by decide)
  simp only [pc, BitVec.add_assoc] at cmp
  exact cmp

end Discv5.ENRDecode.X86_64
