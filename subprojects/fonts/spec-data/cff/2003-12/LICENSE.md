# Copyright and terms of the files in this directory

- Technical Note #5176, "The Compact Font Format Specification", version 1.0, December 4 2003. Copyright © 1996–1998, 2000, 2003 by Adobe
  Systems Incorporated. All rights reserved.
- Technical Note #5177, "The Type 2 Charstring Format", March 16 2000. Copyright © 1996–1998, 2000 by Adobe Systems Incorporated. All rights reserved.

`5176.txt` and `5177.txt` have rows of tables of these two notes, which Adobe publishes at
[adobe-type-tools.github.io/font-tech-notes](https://adobe-type-tools.github.io/font-tech-notes/): the operators of dictionaries and of
charstrings, the limits of an interpreter, and the strings, encodings and charsets that every reader of the format has to know. The rest of
the notes is not here. The changes are this project's: each row is one line, a cell of several lines is one, a footnote stands in its row,
the rows of a list of codes go by their numbers, and in the definitions of operators the bottom of the stack has the sign `⊢`.

They are here by the decision of the project's owner ([spec 060](../../../../../specs/060-sub-projects/spec.md)), so that what this project
says about fonts can be held to the notes word by word. **They are not under the MIT license of the rest of the repository.** Both notes say:

> No part of this publication may be reproduced, stored in a retrieval system, or transmitted, in any form or by any means, electronic,
> mechanical, photocopying, recording, or otherwise, without the prior written consent of the publisher.

About names and warranty #5176 says:

> PostScript is a trademark of Adobe Systems Incorporated. All instances of the name PostScript in the text are references to the
> PostScript language as defined by Adobe Systems Incorporated unless otherwise stated. The name PostScript also is used as a product
> trademark for Adobe Systems’ implementation of the PostScript language interpreter.
>
> Any references to a “PostScript printer,” a “PostScript file,” or a “PostScript driver” refer to printers, files, and driver programs
> (respectively) which are written in or support the PostScript language. The sentences in this book that use “PostScript language” as an
> adjective phrase are so constructed to reinforce that the name refers to the standard language definition as set forth by Adobe Systems
> Incorporated.
>
> Adobe, Adobe Type Manager, ATM, PostScript and the PostScript logo are trademarks of Adobe Systems Incorporated which may be registered
> in certain jurisdictions. Apple and Macintosh are registered trademarks and QuickDraw and TrueType are trademarks of Apple Computer
> Incorporated. Microsoft and Windows are registered trademarks of Microsoft Corporation. Times is a registered trademark of Linotype-Hell
> AG and/or its subsidiaries. All other brand or product names are the trademarks or registered trademarks of their respective holders.
>
> This publication and the information herein is furnished AS IS, is subject to change without notice, and should not be construed as a
> commitment by Adobe Systems Incorporated. Adobe Systems Incorporated assumes no responsibility or liability for any errors or
> inaccuracies, makes no warranty of any kind (express, implied or statutory) with respect to this publication, and expressly disclaims
> any and all warranties of merchantability, fitness for particular purposes and noninfringement of third party rights.

And #5177 says the same with these words about names:

> Adobe, Adobe Type Manager, ATM, Display PostScript, PostScript and the PostScript logo are trademarks of Adobe Systems Incorporated which
> may be registered in certain jurisdictions. Apple and Macintosh are registered trademarks and QuickDraw and TrueType are trademarks of
> Apple Computer Incorporated. Microsoft and Windows are registered trademarks of Microsoft Corporation. All other brand or product names
> are the trademarks or registered trademarks of their respective holders.
