import ImportedProofs.Discv5ENRDecode.RISCV64.Frozen
import ImportedProofs.Discv5ENRDecode.RISCV64.ScanScript

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000



open Crypto.Reference (ByteList)
open Rlp.Reference (Record recordAt WellFormed)
open Portable (sequenceShape acceptedPrefix)

variable {linked : LinkedImage} {s u v : CPU} {size : Nat} {input : ByteList} {rows : Array Record}


variable {value key : Record} {site n : Nat} {t : CPU}

variable {layout : TranslatedMemory} {ram : Addr → Prop} {m start out mid : RegisterMachine}
  {src dst : Addr} {peers left right : List (Option (PeerWrite layout ram))}
  {p q : Plan}

open Discv5.LoadBE.RISCV64 (LoadedImage textRegion byteLoan)
open Discv5.Copy.RISCV64 (codeRegion)
open Crypto.ARM64.Imported (allPerm_true_iff)

structure ScanHost (layout : TranslatedMemory) (ram : Addr → Prop) (linked : LinkedImage)
    (start : RegisterMachine) (s : CPU) (input : ByteList) (size : Nat) (placement : CopyLayout) : Prop where
  platform : DecoderPlatform layout ram start s
  buffers : Buffers s input size
  enough : 10240 ≤ size
  entry : Resident linked s
  names : KeyImage linked s
  loadImage : LoadedImage (loadMap layout s) (loadBEAddress linked)
  loadExec : ∀ offset width, offset + width ≤ Discv5.LoadBE.Image.riscv64Bytes.length →
    s.mem.canExec (loadBEAddress linked + BitVec.ofNat 64 offset) width = true
  loadReturn : ∀ site, LoadSite site → layout.observed (resumePC linked site)
  loadBoundary : ∀ m u, SystemRegistersAgree start m → RAMFrame ram start m →
    VirtualState layout m u → SamePermission s u → ∀ j n, j + n ≤ input.bytes.size →
    Discv5.LoadBE.RISCV64.LinuxBoundary (loadMap layout u) m (textRegion (loadBEAddress linked))
      (byteLoan (wireAddr s input j) n)
  moveImage : MoveLoaded linked s.mem
  moveExec : s.mem.canExec (copyAddress linked) 20 = true
  moveReturn : ∀ site, MoveSite site → placement.executable (resumePC linked site)
  moveMap : ∀ j slot n, j + n ≤ input.bytes.size → slot + n ≤ 3208 →
    MoveMap layout ram placement linked (wireAddr s input j) (fieldPtr s slot) n
  moveBoundary : ∀ m, SystemRegistersAgree start m → RAMFrame ram start m →
    ∀ j slot n, j + n ≤ input.bytes.size → slot + n ≤ 3208 →
    Discv5.Copy.RISCV64.LinuxBoundary placement m (codeRegion (copyAddress linked))
      ⟨wireAddr s input j,n⟩ ⟨fieldPtr s slot,n⟩

variable {placement : CopyLayout} {slot j : Nat}

theorem ScanHost.load (env : ScanHost layout ram linked start s input size placement)
    (here : Live layout ram start s m u) (f : Frozen s u) (args : LoadArgs linked site n u)
    (ptr : u.reg 10 = wireAddr s input j) (fit : j + n ≤ input.bytes.size) :
    LoadGrant layout linked site n m u := by
  refine ⟨?_, fun off width h => (sameExec here.perms _ _).trans (env.loadExec off width h),
    env.loadReturn site args.member, ?_⟩
  · intro i hi
    have exec := (allPerm_true_iff s.mem (·.x) _ _).mp
      (env.loadExec 0 _ (Nat.zero_add _).le) i hi
    rw [BitVec.add_zero] at exec
    exact (f.executable _ exec).trans (env.loadImage i hi)
  · rw [ptr]
    exact env.loadBoundary m u here.system here.frame here.view here.perms j n fit

theorem ScanHost.move (env : ScanHost layout ram linked start s input size placement)
    (here : Live layout ram start s m u) (f : Frozen s u)
    (args : MoveArgs linked site (wireAddr s input j) (fieldPtr s slot) n u)
    (fit : j + n ≤ input.bytes.size) (space : slot + n ≤ 3208) :
    MoveGrant layout ram placement linked site (wireAddr s input j) (fieldPtr s slot) n m u := by
  refine ⟨env.moveMap j slot n fit space, ?_, ?_, env.moveReturn site args.member,
    env.moveBoundary m here.system here.frame j slot n fit space⟩
  · intro i
    have exec := (allPerm_true_iff s.mem (·.x) _ _).mp env.moveExec i.val i.isLt
    exact (f.executable _ exec).trans (env.moveImage i)
  · intro a codeHit dataHit
    have exec := executable_byte ⟨copyAddress linked, 20⟩ env.moveExec a codeHit
    exact write_excludes_exec _ (env.buffers.output.writes _ (env.buffers.field_inside space _ dataHit)) exec

end Discv5.ENRDecode.RISCV64
