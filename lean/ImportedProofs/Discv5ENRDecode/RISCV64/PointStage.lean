import ImportedProofs.Discv5ENRDecode.RISCV64.PointBranch
import ImportedProofs.Discv5ENRDecode.RISCV64.CryptoRejoin

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Crypto.Baseline (Region)
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell entry_read64_cells caller_region_read)
open Rlp.Reference (Record recordAt)
variable {s u v t : CPU} {linked : LinkedImage} {input : ByteList} {size : Nat} {rows : Array Record}
  {layout : TranslatedMemory} {ram : Addr → Prop} {m start : RegisterMachine}
  {peers : List (Option (PeerWrite layout ram))} {groups : List (List Access)}

open Discv5.Imported.Secp256k1Decompress.RISCV64 (scope stepBound)
open EthLib.Networking.Enr (Enr)
open AES128GHASH.RV64 (octets)
variable {record : Enr} {key : ByteArray} {placement : CopyLayout} {out : RegisterMachine}

structure Point.Host (layout : TranslatedMemory) (linked : LinkedImage) (s : CPU) (size : Nat) : Prop where
  mapped : Point.Mapped (decompressAddress linked) s
  text : ∀ a, (Point.text (decompressAddress linked)).Contains a → layout.observed a
  output : ∀ a, (outputBuffer s).Contains a → layout.observed a
  scratch : ∀ a, (scratchBuffer s size).Contains a → layout.observed a
  stack : ∀ a, (stackBuffer s).Contains a → layout.observed a

theorem Point.Host.covers (host : Point.Host layout linked s size)
    (args : Point.Arguments linked s u) (b : Buffers s input size) (enough : 10240 ≤ size) :
    ∀ a, (scope u).protected a → layout.observed a := by
  rintro a ((code | key) | stack | dst)
  · apply host.text
    rw [← args.pc]; exact code
  · exact host.output a (args.key_in b a key)
  · exact host.stack a (args.stack_in b a stack)
  · exact host.scratch a (args.dest_in b enough a dst)

def pointPlan (linked : LinkedImage) (s : CPU) := plan842 linked s +++ jalPlan linked 854

structure PointStage (layout : TranslatedMemory) (ram : Addr → Prop) (linked : LinkedImage)
    (s : CPU) (m : RegisterMachine) (peers : List (Option (PeerWrite layout ram)))
    (groups : List (List Access)) (out : RegisterMachine) : Prop where
  run : ∃ before after pre body post, peers = pre ++ body ++ post ∧
    pre.length = 4 ∧ body.length = groups.length ∧ post.length = 1 ∧
    NativeLocal layout ram linked m pre (pointPlan linked s).obs before ∧
    Point.Native layout ram before body (resumePC linked 854) groups after ∧
    NativeLocal layout ram linked after post (plan858 linked).obs out

structure PointOutcome (linked : LinkedImage) (s v t : CPU) (input : ByteList) (size : Nat)
    (rows : Array Record) (record : Enr) (key : ByteArray) : Prop where
  state : ScanState linked s input rows t
  frame : AuthFrame s (pointEntry linked v) t
  countedAtCall : (pointEntry linked v).mem = counted s v.mem record
  branch : (decompressKey key.data.toList = none ∧ reference size input.bytes = .invalidRecord ∧ t.pc = linkedAddress linked + 1004#64) ∨
    (t.pc = linkedAddress linked + 860#64 ∧
      ∃ bytes, decompressKey key.data.toList = some bytes ∧ octets t.mem (s.reg 11 + 376#64) 64 = bytes)

theorem Scanned.decompress (scan : Scanned linked s u v input rows)
    (res : ScanResult s v input rows u.mem record key)
    (env : ScanHost layout ram linked start s input size placement)
    (host : Point.Host layout linked s size) (here : Live layout ram start s m v) :
    ∃ groups, groups.length ≤ stepBound ∧ Point.Arguments linked s (pointEntry linked v) ∧
      publishedKey s (pointEntry linked v).mem = key.data.toList ∧
      Discv5.Imported.Secp256k1Decompress.RISCV64.CallableEntry (pointEntry linked v) ∧
      ∀ pre body post : List (Option (PeerWrite layout ram)), pre.length = 4 →
      body.length = groups.length → post.length = 1 →
      ∃ out t, PointStage layout ram linked s m (pre ++ body ++ post) groups out ∧
        Live layout ram start s out t ∧ PointOutcome linked s v t input size rows record key ∧
        ∀ other w, Point.Path (pointEntry linked v) other w →
          other.length = groups.length ∧ PointStage layout ram linked s m (pre ++ body ++ post) other out := by
  obtain ⟨setup, st, mem, pc, link, src, dst, bytes, _, _⟩ :=
    scan.point_call res env.buffers env.enough here.perms
  have args : Point.Arguments linked s (pointEntry linked v) :=
    ⟨pc, link, st.reading.cursor.stack, src, dst⟩
  have perm : SamePermission s (pointEntry linked v) :=
    fun a => (here.perms a).trans (setup.permissions a)
  have admitted := args.admit env.buffers env.enough host.mapped st.frozen perm st.permissions
  obtain ⟨groups, returned, path, result, bound⟩ := Point.complete admitted
  refine ⟨groups, bound, args, bytes, admitted, ?_⟩
  intro pre body post p q r
  obtain ⟨before, first, entered⟩ := LocalRun.scheduled setup env.platform here p
  obtain ⟨after, native, resumed⟩ := path.schedule env.platform.toPeerPlatform entered
    (host.covers args env.buffers env.enough) q
  have state := path.restore args env.buffers env.enough st env.entry resumed.perms result
  obtain ⟨last, done, same, branch⟩ := args.branch result res.required bytes state env.enough
  obtain ⟨out, final, live⟩ := LocalRun.scheduled last env.platform resumed r
  have alt := fun other w (run : Point.Path (pointEntry linked v) other w) =>
    path.rejoin env.platform.toPeerPlatform entered (host.covers args env.buffers env.enough) q native resumed run
  rw [link] at native
  refine ⟨out, _, ⟨before, after, pre, body, post, rfl, p, q, r, first, native, final⟩, live,
    ⟨done, ?_, mem, branch⟩, ?_⟩
  · intro a x y z
    rw [same]
    exact path.auth args env.buffers env.enough a x y z
  · intro other w run
    obtain ⟨length, swapped⟩ := alt other w run
    rw [link] at swapped
    exact ⟨length, before, after, pre, body, post, rfl, p, q.trans length.symm, r, first, swapped, final⟩

end Discv5.ENRDecode.RISCV64
