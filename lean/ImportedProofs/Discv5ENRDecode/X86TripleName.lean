import ImportedProofs.Discv5ENRDecode.X86TripleRead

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

open Portable (wireRowBytes)

def udpName (t : Cpu) := nameTest (mergeThird t) .d .rax 8 4 52 2
def ip6Name (t : Cpu) := nameTest t .d .rax 12 4 149 6

theorem ScanState.udp_name (r : ScanState s t a off wire rows)
    (names : NameMapping base layout a s) (pc : t.rip = base + 667#64)
    (image : loaded (chunks layout) base t) (code : CodeAuthority (chunks layout) base a)
    (table : loaded nameImage (namePtr base) t) (args : Dispatch base s t off key value)
    (bits : (mergeThird t).regs.get .rax = thirdWord wire key.offset)
    (width : key.length = 3) (fit : key.offset + key.length ≤ wire.size) :
    LinkedReplay (family base layout) a t (parentTrace Block.at667.ops t) (udpName t) ∧
    ScanState s (udpName t) a off wire rows ∧ Dispatch base s (udpName t) off key value ∧
    (udpName t).regs.get .rax = thirdWord wire key.offset ∧
    (udpName t).rip = if wireRowBytes wire key = byteString [0x75,0x64,0x70]
      then base + 675#64 else base + 727#64 := by
  have first := run_merge_third a t r.regs.live
  have ptr : (mergeThird t).regs.get .r11 = namePtr base := args.names
  have here : (mergeThird t).rip = base + 669#64 := by
    change t.rip + 2#64 = _
    rw [pc, BitVec.add_assoc]; rfl
  have last := run_name_test a _ .d .rax 8 4 52 2 first.live
    (by rw [ptr]; exact names.read 8 4 (by decide))
    (by simp only [here, BitVec.add_assoc]; exact (code.code 727 (by rw [size_eq]; decide)).1)
  have run : Run a t Block.at667.ops (udpName t) := first.append last
  refine ⟨run.replay (b := .at667) pc image code, ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩,
    r.payload, r.bytes, r.signature, r.seq⟩, ⟨⟨args.keyArgs.ptr, args.keyArgs.width⟩, args.payload, args.size, args.names⟩, bits, ?_⟩
  have cmp := name_decision (t := mergeThird t) table ptr .d .rax 8 4 52 2 (by decide)
  simp only [bits, here, BitVec.add_assoc, udp_match width fit] at cmp
  exact cmp

theorem ScanState.ip6_name (r : ScanState s t a off wire rows)
    (names : NameMapping base layout a s) (pc : t.rip = base + 727#64)
    (image : loaded (chunks layout) base t) (code : CodeAuthority (chunks layout) base a)
    (table : loaded nameImage (namePtr base) t) (args : Dispatch base s t off key value)
    (bits : t.regs.get .rax = thirdWord wire key.offset)
    (width : key.length = 3) (fit : key.offset + key.length ≤ wire.size) :
    LinkedReplay (family base layout) a t (parentTrace Block.at727.ops t) (ip6Name t) ∧
    ScanState s (ip6Name t) a off wire rows ∧ Dispatch base s (ip6Name t) off key value ∧
    (ip6Name t).rip = if wireRowBytes wire key = byteString [0x69,0x70,0x36]
      then base + 737#64 else base + 886#64 := by
  have run : Run a t Block.at727.ops (ip6Name t) :=
    run_name_test a t .d .rax 12 4 149 6 r.regs.live
      (by rw [args.names]; exact names.read 12 4 (by decide))
      (by simp only [pc, BitVec.add_assoc]; exact (code.code 886 (by rw [size_eq]; decide)).1)
  refine ⟨run.replay (b := .at727) pc image code, ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩,
    r.payload, r.bytes, r.signature, r.seq⟩, ⟨⟨args.keyArgs.ptr, args.keyArgs.width⟩, args.payload, args.size, args.names⟩, ?_⟩
  have cmp := name_decision table args.names .d .rax 12 4 149 6 (by decide)
  simp only [bits, pc, BitVec.add_assoc, ip6_match width fit] at cmp
  exact cmp

end Discv5.ENRDecode.X86_64
